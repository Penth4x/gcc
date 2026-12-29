/* FR30 specific functions.
   Copyright (C) 1998-2026 Free Software Foundation, Inc.
   Contributed by Cygnus Solutions.

   This file is part of GCC.

   GCC is free software; you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation; either version 3, or (at your option)
   any later version.

   GCC is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with GCC; see the file COPYING3.  If not see
   <http://www.gnu.org/licenses/>.  */

/*{{{  Includes */

#define IN_TARGET_CODE 1

#include "config.h"
#include "system.h"
#include "coretypes.h"
#include "backend.h"
#include "target.h"
#include "rtl.h"
#include "tree.h"
#include "stringpool.h"
#include "attribs.h"
#include "diagnostic-core.h"
#include "df.h"
#include "memmodel.h"
#include "emit-rtl.h"
#include "stor-layout.h"
#include "varasm.h"
#include "output.h"
#include "expr.h"
#include "builtins.h"
#include "calls.h"
#include "insn-config.h"
#include "recog.h"
#include "opts.h"
#include "predict.h"

/* This file should be included last.  */
#include "target-def.h"

/*}}}*/
/*{{{  Function Prologues & Epilogues */

/* The FR30 stack looks like this:

             Before call                       After call
   FP ->|                       |       |                       |
        +-----------------------+       +-----------------------+       high
        |                       |       |                       |       memory
        |  local variables,     |       |  local variables,     |
        |  reg save area, etc.  |       |  reg save area, etc.  |
        |                       |       |                       |
        +-----------------------+       +-----------------------+
        |                       |       |                       |
        | args to the func that |       |  args to this func.   |
        | is being called that  |       |                       |
   SP ->| do not fit in regs    |       |                       |
        +-----------------------+       +-----------------------+
                                        |  args that used to be |  \
                                        | in regs; only created |   |  pretend_size
                                   AP-> |   for vararg funcs    |  /
                                        +-----------------------+
                                        |                       |  \
                                        |  register save area   |   |
                                        |                       |   |
					+-----------------------+   |  reg_size
                                        |    return address     |   |
					+-----------------------+   |
                                   FP ->|   previous frame ptr  |  /
                                        +-----------------------+
                                        |                       |  \
                                        |  local variables      |   |  var_size
                                        |                       |  /
                                        +-----------------------+
                                        |                       |  \
     low                                |  room for args to     |   |
     memory                             |  other funcs called   |   |  args_size
                                        |  from this one        |   |
                                   SP ->|                       |  /
                                        +-----------------------+

   Note, AP is a fake hard register.  It will be eliminated in favor of
   SP or FP as appropriate.

   Note, Some or all of the stack sections above may be omitted if they
   are not needed.  */

/* Structure to be filled in by fr30_compute_frame_size() with register
   save masks, and offsets for the current function.  */
struct fr30_frame_info
{
  unsigned int total_size;	/* # Bytes that the entire frame takes up.  */
  unsigned int pretend_size;	/* # Bytes we push and pretend caller did.  */
  unsigned int args_size;	/* # Bytes that outgoing arguments take up.  */
  unsigned int reg_size;	/* # Bytes needed to store regs.  */
  unsigned int var_size;	/* # Bytes that variables take up.  */
  unsigned int frame_size;      /* # Bytes in current frame.  */
  unsigned int gmask;		/* Mask of saved registers.  */
  unsigned int save_fp;		/* Nonzero if frame pointer must be saved.  */
  unsigned int save_rp;		/* Nonzero if return pointer must be saved.  */
  int          initialised;	/* Nonzero if frame size already calculated.  */
     int used_enter;	/* Nonzero if prologue emitted ENTER (R14 = frame link).  */
};

/* Current frame information calculated by fr30_compute_frame_size().  */
static struct fr30_frame_info 	current_frame_info;

/* Zero structure to initialize current_frame_info.  */
static struct fr30_frame_info 	zero_frame_info;

static void fr30_setup_incoming_varargs (cumulative_args_t,
					 const function_arg_info &,
					 int *, int);
static bool fr30_must_pass_in_stack (const function_arg_info &);
static int fr30_arg_partial_bytes (cumulative_args_t,
				   const function_arg_info &);
static rtx fr30_function_arg (cumulative_args_t, const function_arg_info &);
static void fr30_function_arg_advance (cumulative_args_t,
				       const function_arg_info &);
static bool fr30_frame_pointer_required (void);
static rtx fr30_function_value (const_tree, const_tree, bool);
static rtx fr30_libcall_value (machine_mode, const_rtx);
static bool fr30_function_value_regno_p (const unsigned int);
static bool fr30_can_eliminate (const int, const int);
static bool fr30_legitimate_address_p (machine_mode, rtx, bool,
				       code_helper = ERROR_MARK);
static bool fr30_rtx_costs (rtx, machine_mode, int, int, int *, bool);
static int  fr30_address_cost (rtx, machine_mode, addr_space_t, bool);
static int  fr30_register_move_cost (machine_mode, reg_class_t, reg_class_t);
static int  fr30_memory_move_cost (machine_mode, reg_class_t, bool);
static void fr30_option_override (void);
static rtx_insn *fr30_md_asm_adjust (vec<rtx> &, vec<rtx> &,
				     vec<machine_mode> &, vec<const char *> &,
				     vec<rtx> &, vec<rtx> &, HARD_REG_SET &,
				     location_t);
static bool fr30_small_register_classes_for_mode_p (machine_mode);
static void fr30_asm_trampoline_template (FILE *);
static void fr30_trampoline_init (rtx, tree, rtx);
static int fr30_num_arg_regs (const function_arg_info &);

#define FRAME_POINTER_MASK 	(1 << (FRAME_POINTER_REGNUM))
#define RETURN_POINTER_MASK 	(1 << (RETURN_POINTER_REGNUM))

/* Tell prologue and epilogue if register REGNO should be saved / restored.
   The return address and frame pointer are treated separately.
   Don't consider them here.  */
#define MUST_SAVE_REGISTER(regno)      \
  (   (regno) != RETURN_POINTER_REGNUM \
   && (regno) != FRAME_POINTER_REGNUM  \
   && df_regs_ever_live_p (regno)      \
   && ! call_used_or_fixed_reg_p (regno))

#define MUST_SAVE_FRAME_POINTER	 (df_regs_ever_live_p (FRAME_POINTER_REGNUM)  || frame_pointer_needed)
#define MUST_SAVE_RETURN_POINTER (df_regs_ever_live_p (RETURN_POINTER_REGNUM) || crtl->profile)

#if UNITS_PER_WORD == 4
#define WORD_ALIGN(SIZE) (((SIZE) + 3) & ~3)
#endif

/* Initialize the GCC target structure.  */
#undef  TARGET_ASM_ALIGNED_HI_OP
#define TARGET_ASM_ALIGNED_HI_OP "\t.hword\t"
#undef  TARGET_ASM_ALIGNED_SI_OP
#define TARGET_ASM_ALIGNED_SI_OP "\t.word\t"

#undef  TARGET_PROMOTE_PROTOTYPES
#define TARGET_PROMOTE_PROTOTYPES hook_bool_const_tree_true
#undef  TARGET_PASS_BY_REFERENCE
#define TARGET_PASS_BY_REFERENCE hook_pass_by_reference_must_pass_in_stack

/* --- interrupt handler support (fcc __interrupt parity) --- */

/* Return true if the function has the "interrupt" attribute.  */
static bool
fr30_is_interrupt_func (void)
{
  return (current_function_decl != NULL_TREE
	  && lookup_attribute ("interrupt",
			       DECL_ATTRIBUTES (current_function_decl)) != NULL);
}

static tree
fr30_handle_interrupt_attribute (tree *node, tree name,
				  tree args ATTRIBUTE_UNUSED,
				  int flags ATTRIBUTE_UNUSED,
				  bool *no_add_attrs)
{
  if (TREE_CODE (*node) != FUNCTION_TYPE
      && TREE_CODE (*node) != FUNCTION_DECL
      && TREE_CODE (*node) != FIELD_DECL
      && TREE_CODE (*node) != TYPE_DECL)
    {
      warning (OPT_Wattributes, "%qE attribute only applies to functions",
	       name);
      *no_add_attrs = true;
    }

  /* Interrupt handlers take no arguments.  */
  tree func_type = *node;
  if (TREE_CODE (func_type) == FUNCTION_DECL)
    func_type = TREE_TYPE (func_type);
  if (TREE_CODE (func_type) == FUNCTION_TYPE)
    {
      tree parms = TYPE_ARG_TYPES (func_type);
      if (parms != void_list_node)
	{
	  error ("interrupt handlers cannot have arguments");
	  *no_add_attrs = true;
	}
    }

  return NULL_TREE;
}


/* Table of FR30-specific attributes.  */
TARGET_GNU_ATTRIBUTES (fr30_attribute_table,
  {
    /* { name, min_num_args, max_num_args, decl_req, type_req, fn_type_req,
	 affects_type_identity, handler, exclude } */
    { "interrupt",	0, 0, true,  false, false, false,
      fr30_handle_interrupt_attribute, NULL },
  }
);

#undef  TARGET_ATTRIBUTE_TABLE
#define TARGET_ATTRIBUTE_TABLE		fr30_attribute_table

#undef  TARGET_ARG_PARTIAL_BYTES
#define TARGET_ARG_PARTIAL_BYTES fr30_arg_partial_bytes
#undef  TARGET_FUNCTION_ARG
#define TARGET_FUNCTION_ARG fr30_function_arg
#undef  TARGET_FUNCTION_ARG_ADVANCE
#define TARGET_FUNCTION_ARG_ADVANCE fr30_function_arg_advance

#undef TARGET_FUNCTION_VALUE
#define TARGET_FUNCTION_VALUE fr30_function_value
#undef TARGET_LIBCALL_VALUE
#define TARGET_LIBCALL_VALUE fr30_libcall_value
#undef TARGET_FUNCTION_VALUE_REGNO_P
#define TARGET_FUNCTION_VALUE_REGNO_P fr30_function_value_regno_p

#undef  TARGET_SETUP_INCOMING_VARARGS
#define TARGET_SETUP_INCOMING_VARARGS fr30_setup_incoming_varargs
#undef  TARGET_MUST_PASS_IN_STACK
#define TARGET_MUST_PASS_IN_STACK fr30_must_pass_in_stack

#undef TARGET_FRAME_POINTER_REQUIRED
#define TARGET_FRAME_POINTER_REQUIRED fr30_frame_pointer_required

#undef TARGET_CAN_ELIMINATE
#define TARGET_CAN_ELIMINATE fr30_can_eliminate

#undef TARGET_LRA_P
#define TARGET_LRA_P hook_bool_void_false

#undef TARGET_LEGITIMATE_ADDRESS_P
#define TARGET_LEGITIMATE_ADDRESS_P fr30_legitimate_address_p

#undef TARGET_RTX_COSTS
#define TARGET_RTX_COSTS fr30_rtx_costs

#undef TARGET_ADDRESS_COST
#define TARGET_ADDRESS_COST fr30_address_cost

#undef TARGET_REGISTER_MOVE_COST
#define TARGET_REGISTER_MOVE_COST fr30_register_move_cost

#undef TARGET_MEMORY_MOVE_COST
#define TARGET_MEMORY_MOVE_COST fr30_memory_move_cost

#undef TARGET_OPTION_OVERRIDE
#define TARGET_OPTION_OVERRIDE fr30_option_override

#undef TARGET_MD_ASM_ADJUST
#define TARGET_MD_ASM_ADJUST fr30_md_asm_adjust

#undef TARGET_SMALL_REGISTER_CLASSES_FOR_MODE_P
#define TARGET_SMALL_REGISTER_CLASSES_FOR_MODE_P \
  fr30_small_register_classes_for_mode_p

#undef TARGET_NARROW_VOLATILE_BITFIELD
#define TARGET_NARROW_VOLATILE_BITFIELD hook_bool_void_true

#undef TARGET_ASM_TRAMPOLINE_TEMPLATE
#define TARGET_ASM_TRAMPOLINE_TEMPLATE fr30_asm_trampoline_template
#undef TARGET_TRAMPOLINE_INIT
#define TARGET_TRAMPOLINE_INIT fr30_trampoline_init

#undef TARGET_CONSTANT_ALIGNMENT
#define TARGET_CONSTANT_ALIGNMENT constant_alignment_word_strings

#undef  TARGET_HAVE_SPECULATION_SAFE_VALUE
#define TARGET_HAVE_SPECULATION_SAFE_VALUE speculation_safe_value_not_needed

struct gcc_target targetm = TARGET_INITIALIZER;


/* Worker function for TARGET_CAN_ELIMINATE.  */

bool
fr30_can_eliminate (const int from ATTRIBUTE_UNUSED, const int to)
{
  return (to == FRAME_POINTER_REGNUM || ! frame_pointer_needed);
}

/* Return true if X is a valid base register for memory addressing.  */

static bool
fr30_reg_ok_for_base_p (rtx x, bool strict)
{
  if (!REG_P (x))
    return false;
  unsigned int regno = REGNO (x);
  if (strict)
    return regno <= STACK_POINTER_REGNUM;
  return (regno <= STACK_POINTER_REGNUM
	  || regno == ARG_POINTER_REGNUM
	  || regno >= FIRST_PSEUDO_REGISTER);
}

/* Return true if X is a valid index register (R13) for @(R13, Rj).  */

static bool
fr30_reg_ok_for_index_p (rtx x, bool strict)
{
  if (!REG_P (x))
    return false;
  unsigned int regno = REGNO (x);
  if (strict)
    return regno == ACCUMULATOR_REGNUM;
  return (regno == ACCUMULATOR_REGNUM
	  || regno >= FIRST_PSEUDO_REGISTER);
}

/* Implement TARGET_LEGITIMATE_ADDRESS_P.  */

static bool
fr30_legitimate_address_p (machine_mode mode, rtx x, bool strict,
			   code_helper)
{
  if (fr30_reg_ok_for_base_p (x, strict))
    return true;

  if (GET_CODE (x) == PLUS)
    {
      rtx op0 = XEXP (x, 0);
      rtx op1 = XEXP (x, 1);

      /* @(R15, udisp6): 32-bit word loads/stores only, 4-byte aligned 0..60.  */
      if ((mode == SImode || mode == SFmode)
	  && REG_P (op0)
	  && REGNO (op0) == STACK_POINTER_REGNUM
	  && CONST_INT_P (op1)
	  && IN_RANGE (INTVAL (op1), 0, (1 << 6) - 4)
	  && (INTVAL (op1) & 3) == 0)
	return true;

      /* @(R14, disp10/9/8): signed FP displacements scaled by mode width:
	 SI/SF: -512..508 (4-byte aligned, disp10)
	 HI:    -256..254 (2-byte aligned, disp9)
	 QI:    -128..127 (byte-aligned, disp8).  */
      if (REG_P (op0)
	  && (REGNO (op0) == FRAME_POINTER_REGNUM
	      || (!strict && REGNO (op0) == ARG_POINTER_REGNUM))
	  && CONST_INT_P (op1))
	{
	  HOST_WIDE_INT val = INTVAL (op1);
	  if ((mode == SImode || mode == SFmode)
	      && IN_RANGE (val, -(1 << 9), (1 << 9) - 4)
	      && (val & 3) == 0)
	    return true;
	  if (mode == HImode
	      && IN_RANGE (val, -(1 << 8), (1 << 8) - 2)
	      && (val & 1) == 0)
	    return true;
	  if (mode == QImode
	      && IN_RANGE (val, -(1 << 7), (1 << 7) - 1))
	    return true;
	}

      /* @(R13, Rj): register + register addressing for QI/HI/SI/SF.  */
      if (mode == QImode || mode == HImode || mode == SImode || mode == SFmode)
	{
	  if (fr30_reg_ok_for_base_p (op0, strict)
	      && fr30_reg_ok_for_index_p (op1, strict))
	    return true;
	  if (fr30_reg_ok_for_index_p (op0, strict)
	      && fr30_reg_ok_for_base_p (op1, strict))
	    return true;
	}
    }

  return false;
}

/* Implement TARGET_SMALL_REGISTER_CLASSES_FOR_MODE_P.
   R13_REGS is a single-register class used as INDEX_REG_CLASS for @(R13, Rj).
   Returning true matches SuperH (R0_REGS) and prevents passes from extending
   explicit hard-register lifetimes into spill conflicts.  */

static bool
fr30_small_register_classes_for_mode_p (machine_mode mode ATTRIBUTE_UNUSED)
{
  return true;
}

/* Silicon-calibrated FR60 (Milbeaut M-4, 126 MHz, 8 KB I-cache, no D-cache)
   cost model measured from 114 cached-ROM kernels on physical K10D silicon:
     - 1 cycle (7.93 ns) = COSTS_N_INSNS (1)
     - ALU / shifts / extsb..extuh / ldi:8 / ldi:20 = 1.0 cyc
     - ldi:32 (6 bytes) = 1.5 cyc (fetch penalty) + I-cache pressure
     - mulh / muluh (16x16) = 3.0 cyc blocking + mov mdl = 4 cyc (4 B)
     - mul / mulu (32x32)   = 5.0 cyc blocking + mov mdl = 6 cyc (4 B)
     - udivmodsi4 (div0u + 32x div1 + mov mdl/mdh) = 34 cyc (72 B)
     - @rX, @(r13, rX), @(r14, disp) all have identical 0-cycle addr overhead
     - SRAM/SDRAM loads/stores are far more expensive than reg ops or ldi:8/20.  */

static bool
fr30_rtx_costs (rtx x, machine_mode mode, int outer_code, int opno ATTRIBUTE_UNUSED,
		int *total, bool speed)
{
  const int code = GET_CODE (x);

  switch (code)
    {
    case CONST_INT:
      {
	HOST_WIDE_INT val = INTVAL (x);
	if (outer_code == PLUS || outer_code == MINUS)
	  {
	    if (IN_RANGE (val, -16, 15))
	      {
		*total = 0;
		return true;
	      }
	  }
	else if (outer_code == ASHIFT || outer_code == ASHIFTRT
		 || outer_code == LSHIFTRT)
	  {
	    if (IN_RANGE (val, 0, 31))
	      {
		*total = 0;
		return true;
	      }
	  }
	else if (outer_code == COMPARE)
	  {
	    if (IN_RANGE (val, -16, 15))
	      {
		*total = 0;
		return true;
	      }
	  }
	else if (outer_code == SET)
	  {
	    if (IN_RANGE (val, 0, 255))
	      {
		*total = 0;
		return true;
	      }
	    if (mode == HImode || IN_RANGE (val, 256, 0xfffff))
	      {
		*total = speed ? COSTS_N_INSNS (1) : COSTS_N_INSNS (2);
		return true;
	      }
	    *total = speed ? COSTS_N_INSNS (2) : COSTS_N_INSNS (3);
	    return true;
	  }

	if (IN_RANGE (val, 0, 255))
	  *total = COSTS_N_INSNS (1);
	else if (mode == HImode || IN_RANGE (val, 256, 0xfffff))
	  *total = speed ? COSTS_N_INSNS (1) : COSTS_N_INSNS (2);
	else
	  *total = speed ? COSTS_N_INSNS (2) : COSTS_N_INSNS (3);
	return true;
      }

    case CONST:
    case LABEL_REF:
    case SYMBOL_REF:
      /* Loaded via 6-byte ldi:32.  */
      *total = speed ? COSTS_N_INSNS (2) : COSTS_N_INSNS (3);
      return true;

    case MEM:
      /* Uncached SDRAM / on-chip SRAM access; prefer keeping values in regs.  */
      *total = speed ? COSTS_N_INSNS (4) : COSTS_N_INSNS (1);
      return false;

    case MULT:
      {
	if (mode == DImode)
	  {
	    *total = speed ? COSTS_N_INSNS (7) : COSTS_N_INSNS (3);
	    return false;
	  }
	if (mode == SImode)
	  {
	    rtx op0 = XEXP (x, 0);
	    rtx op1 = XEXP (x, 1);
	    /* 16x16 widening multiply -> mulh/muluh (3 cyc + mov mdl = 4 cyc).  */
	    bool ext0 = (GET_CODE (op0) == SIGN_EXTEND || GET_CODE (op0) == ZERO_EXTEND)
			&& GET_MODE_SIZE (GET_MODE (XEXP (op0, 0))) <= 2;
	    bool ext1 = (GET_CODE (op1) == SIGN_EXTEND || GET_CODE (op1) == ZERO_EXTEND)
			&& GET_MODE_SIZE (GET_MODE (XEXP (op1, 0))) <= 2;
	    bool imm16 = CONST_INT_P (op1) && IN_RANGE (INTVAL (op1), -32768, 65535);
	    if ((ext0 && (ext1 || imm16)) || (ext1 && CONST_INT_P (op0)))
	      *total = speed ? COSTS_N_INSNS (4) : COSTS_N_INSNS (2);
	    else
	      *total = speed ? COSTS_N_INSNS (6) : COSTS_N_INSNS (2);
	    return false;
	  }
	*total = speed ? COSTS_N_INSNS (4) : COSTS_N_INSNS (2);
	return false;
      }

    case UDIV:
    case UMOD:
      /* Inline div0u + 32x div1 + mov mdl/mdh = 34 cyc, 72 B!  */
      *total = speed ? COSTS_N_INSNS (34) : COSTS_N_INSNS (36);
      return false;

    case DIV:
    case MOD:
      /* Signed divide/mod uses libgcc helper.  */
      *total = speed ? COSTS_N_INSNS (42) : COSTS_N_INSNS (6);
      return false;

    case PLUS:
    case MINUS:
    case AND:
    case IOR:
    case XOR:
    case NEG:
    case NOT:
    case ASHIFT:
    case ASHIFTRT:
    case LSHIFTRT:
    case SIGN_EXTEND:
    case ZERO_EXTEND:
    case COMPARE:
      *total = COSTS_N_INSNS (1);
      return false;

    default:
      return false;
    }
}

static int
fr30_address_cost (rtx address, machine_mode mode ATTRIBUTE_UNUSED,
		   addr_space_t as ATTRIBUTE_UNUSED, bool speed ATTRIBUTE_UNUSED)
{
  if (REG_P (address))
    return 1;
  if (GET_CODE (address) == PLUS)
    {
      rtx op0 = XEXP (address, 0);
      rtx op1 = XEXP (address, 1);
      /* @(r14, disp) and @(r15, disp) have 0 extra cycles on Body #1.  */
      if (REG_P (op0) && CONST_INT_P (op1))
	return 1;
      /* @(r13, rX) also has 0 extra cycles; cost 2 prefers plain @rX when free
	 while preventing IVOPTS from exploding extra induction pointers.  */
      if (REG_P (op0) && REG_P (op1))
	return 2;
    }
  return 4;
}

static int
fr30_register_move_cost (machine_mode mode, reg_class_t from, reg_class_t to)
{
  int words = (GET_MODE_SIZE (mode) + UNITS_PER_WORD - 1) / UNITS_PER_WORD;
  if (words < 1)
    words = 1;
  /* Slight extra pressure cost on single-reg R13_REGS to avoid clobbering it;
     keep same-class cost == 2 so GCC skips redundant constraint checks.  */
  if (from != to && (from == R13_REGS || to == R13_REGS))
    return 3 * words;
  return 2 * words;
}

static void
fr30_option_override (void)
{
  /* Pre-RA instruction scheduling (sched1) lengthens live ranges and causes
     excessive stack spills on 14-GPR FR30/FR60 (where every spill hits
     uncached SRAM/SDRAM).  Keep post-RA sched2 enabled for load-use hiding
     without spill growth, unless the user explicitly passed -fschedule-insns.  */
  if (flag_schedule_insns && !OPTION_SET_P (flag_schedule_insns))
    flag_schedule_insns = 0;
}

/* Mark CC (reg 16) as implicitly clobbered on all inline asm statements,
   matching CC0-migration contract (like x86/ARM/VAX) so sched2/combine cannot
   move compares across inline asm (e.g. div0u/div1) that omits "cc".  */
static rtx_insn *
fr30_md_asm_adjust (vec<rtx> &outputs ATTRIBUTE_UNUSED,
		    vec<rtx> &inputs ATTRIBUTE_UNUSED,
		    vec<machine_mode> &input_modes ATTRIBUTE_UNUSED,
		    vec<const char *> &constraints ATTRIBUTE_UNUSED,
		    vec<rtx> &/*uses*/,
		    vec<rtx> &clobbers, HARD_REG_SET &clobbered_regs,
		    location_t /*loc*/)
{
  clobbers.safe_push (gen_rtx_REG (CCmode, CONDITION_CODE_REGNUM));
  SET_HARD_REG_BIT (clobbered_regs, CONDITION_CODE_REGNUM);
  return NULL;
}

static int
fr30_memory_move_cost (machine_mode mode, reg_class_t rclass ATTRIBUTE_UNUSED,
		       bool in ATTRIBUTE_UNUSED)
{
  int words = (GET_MODE_SIZE (mode) + UNITS_PER_WORD - 1) / UNITS_PER_WORD;
  if (words < 1)
    words = 1;
  /* On-chip SRAM (~67 ns) / SDRAM (~83-214 ns) spills are far slower than
     register moves (2) or rematerializing ldi:8/ldi:20.  */
  return 10 * words;
}

/* Returns the number of bytes offset between FROM_REG and TO_REG
   for the current function.  As a side effect it fills in the
   current_frame_info structure, if the data is available.  */
unsigned int
fr30_compute_frame_size (int from_reg, int to_reg)
{
  int 		regno;
  unsigned int 	return_value;
  unsigned int	var_size;
  unsigned int	args_size;
  unsigned int	pretend_size;
  unsigned int 	reg_size;
  unsigned int 	gmask;

  var_size	= WORD_ALIGN (get_frame_size ());
  args_size	= WORD_ALIGN (crtl->outgoing_args_size);
  pretend_size	= crtl->args.pretend_args_size;

  reg_size	= 0;
  gmask		= 0;

  /* Calculate space needed for registers.  */
  for (regno = 0; regno < FIRST_PSEUDO_REGISTER; regno ++)
    {
      if (MUST_SAVE_REGISTER (regno))
	{
	  reg_size += UNITS_PER_WORD;
	  gmask |= 1 << regno;
	}
    }

  /* Interrupt handlers: the interrupt save list (R0-R7, R12, R13, MDH,
     MDL, RP) already preserves every call-clobbered register the normal
     path would save.  Clear the overlap so non-leaf handlers do not push
     RP (and R12/R13) twice.  R8-R11/R14 stays if the handler uses them.  */
  if (fr30_is_interrupt_func ())
    {
      gmask &= ~0x30ffu;	/* R0-R7 | R12 | R13 */
      reg_size = __builtin_popcount (gmask) * UNITS_PER_WORD;
    }

  current_frame_info.save_fp = MUST_SAVE_FRAME_POINTER;
  current_frame_info.save_rp = MUST_SAVE_RETURN_POINTER;
  if (fr30_is_interrupt_func ())
    current_frame_info.save_rp = 0;

  /* When r14 is only saved as a callee-saved GPR (!frame_pointer_needed) and
     we are already saving high-bank registers (r8..r13) with a frame that fits
     in addsp (<= 508 B), fold r14 into gmask so stm1/ldm1 save and restore it
     for free instead of separate enter + ld @r15+, r14 instructions.  */
  if (!frame_pointer_needed
      && current_frame_info.save_fp
      && (gmask & 0x7f00u) != 0
      && (args_size + var_size) <= 508)
    {
      gmask |= (1u << FRAME_POINTER_REGNUM);
      reg_size += UNITS_PER_WORD;
      current_frame_info.save_fp = 0;
    }

  reg_size += (current_frame_info.save_fp + current_frame_info.save_rp)
	       * UNITS_PER_WORD;

  /* Save computed information.  */
  current_frame_info.pretend_size = pretend_size;
  current_frame_info.var_size     = var_size;
  current_frame_info.args_size    = args_size;
  current_frame_info.reg_size	  = reg_size;
  current_frame_info.frame_size   = args_size + var_size;
  current_frame_info.total_size   = args_size + var_size + reg_size + pretend_size;
  current_frame_info.gmask	  = gmask;
  current_frame_info.initialised  = reload_completed;
  current_frame_info.used_enter    = 0;

  /* Calculate the required distance.  */
  return_value = 0;

  if (to_reg == STACK_POINTER_REGNUM)
    return_value += args_size + var_size;

  if (from_reg == ARG_POINTER_REGNUM)
    return_value += reg_size;

  return return_value;
}

/* Called after register allocation to add any instructions needed for the
   prologue.  Using a prologue insn is favored compared to putting all of the
   instructions in output_function_prologue(), since it allows the scheduler
   to intermix instructions with the saves of the caller saved registers.  In
   some cases, it might be necessary to emit a barrier instruction as the last
   insn to prevent such scheduling.  */

/* Emit stm0/stm1 (or single movsi_push) for MASK (all bits in 0..7 or 8..14).
   Hardware pushes in descending register order (highest reg at SP-4).  */
static void
fr30_emit_stm (unsigned int mask)
{
  int regs[8];
  int n = 0;

  for (int regno = 14; regno >= 0; regno--)
    if (mask & (1u << regno))
      regs[n++] = regno;

  if (n == 0)
    return;

  if (n == 1)
    {
      rtx_insn *insn = emit_insn (gen_movsi_push (gen_rtx_REG (Pmode, regs[0])));
      RTX_FRAME_RELATED_P (insn) = 1;
      return;
    }

  rtvec vec = rtvec_alloc (n + 1);
  rtx sp_adj = gen_rtx_SET (stack_pointer_rtx,
			    plus_constant (Pmode, stack_pointer_rtx, -4 * n));
  RTX_FRAME_RELATED_P (sp_adj) = 1;
  RTVEC_ELT (vec, 0) = sp_adj;

  for (int k = 0; k < n; k++)
    {
      rtx addr = plus_constant (Pmode, stack_pointer_rtx, -4 * (k + 1));
      rtx st = gen_rtx_SET (gen_frame_mem (Pmode, addr),
			    gen_rtx_REG (Pmode, regs[k]));
      RTX_FRAME_RELATED_P (st) = 1;
      RTVEC_ELT (vec, k + 1) = st;
    }

  rtx_insn *insn = emit_insn (gen_rtx_PARALLEL (VOIDmode, vec));
  RTX_FRAME_RELATED_P (insn) = 1;
}

/* Emit ldm0/ldm1 (or single movsi_pop) for MASK (all bits in 0..7 or 8..14).
   Hardware pops in ascending register order (lowest reg from @SP).  */
static void
fr30_emit_ldm (unsigned int mask)
{
  int regs[8];
  int n = 0;

  for (int regno = 0; regno <= 14; regno++)
    if (mask & (1u << regno))
      regs[n++] = regno;

  if (n == 0)
    return;

  if (n == 1)
    {
      emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, regs[0])));
      return;
    }

  rtvec vec = rtvec_alloc (n + 1);
  RTVEC_ELT (vec, 0) = gen_rtx_SET (stack_pointer_rtx,
				    plus_constant (Pmode, stack_pointer_rtx,
						   4 * n));
  for (int k = 0; k < n; k++)
    {
      rtx addr = (k == 0)
		 ? stack_pointer_rtx
		 : plus_constant (Pmode, stack_pointer_rtx, 4 * k);
      RTVEC_ELT (vec, k + 1) = gen_rtx_SET (gen_rtx_REG (Pmode, regs[k]),
					    gen_frame_mem (Pmode, addr));
    }

  emit_insn (gen_rtx_PARALLEL (VOIDmode, vec));
}

void
fr30_expand_prologue (void)
{
  int regno;
  rtx_insn *insn;

  if (! current_frame_info.initialised)
    fr30_compute_frame_size (0, 0);

  /* Interrupt handlers: save the entire machine state exactly as fcc
     does (STM0 R0-R7, STM1 R12-R13, MDH, MDL, RP), then fall through to
     the normal prologue (which will save nothing extra unless the frame
     needs it).  */
  if (fr30_is_interrupt_func ())
    {
      fr30_emit_stm (0x00ff);
      fr30_emit_stm (0x3000);
      insn = emit_insn (gen_movsi_push (gen_rtx_REG (Pmode, MD_HIGH_REGNUM)));
      RTX_FRAME_RELATED_P (insn) = 1;
      insn = emit_insn (gen_movsi_push (gen_rtx_REG (Pmode, MD_LOW_REGNUM)));
      RTX_FRAME_RELATED_P (insn) = 1;
      insn = emit_insn (gen_movsi_push (gen_rtx_REG (Pmode, RETURN_POINTER_REGNUM)));
      RTX_FRAME_RELATED_P (insn) = 1;
    }

  /* This cases shouldn't happen.  Catch it now.  */
  gcc_assert (current_frame_info.total_size || !current_frame_info.gmask);

  /* Allocate space for register arguments if this is a variadic function.  */
  if (current_frame_info.pretend_size)
    {
      int regs_to_save = current_frame_info.pretend_size / UNITS_PER_WORD;
      unsigned int pmask = 0;

      /* Push argument registers into the pretend arg area.  */
      for (regno = FIRST_ARG_REGNUM + FR30_NUM_ARG_REGS; regno --, regs_to_save --;)
	pmask |= (1u << regno);
      fr30_emit_stm (pmask);
    }

  if (current_frame_info.gmask)
    {
      /* Save any needed call-saved regs (descending: high bank then low bank).  */
      fr30_emit_stm (current_frame_info.gmask & 0x7f00u);
      fr30_emit_stm (current_frame_info.gmask & 0x00ffu);
    }

  /* Save return address if necessary.  */
  if (current_frame_info.save_rp)
    {
      insn = emit_insn (gen_movsi_push (gen_rtx_REG (Pmode,
      						     RETURN_POINTER_REGNUM)));
      RTX_FRAME_RELATED_P (insn) = 1;
    }

  /* Save old frame pointer and create new one, if necessary.  */
  if (current_frame_info.save_fp)
    {
      if (current_frame_info.frame_size < ((1 << 10) - UNITS_PER_WORD))
        {
	  int enter_size = current_frame_info.frame_size + UNITS_PER_WORD;
	  rtx pattern;

	  insn = emit_insn (gen_enter_func (GEN_INT (enter_size)));
          RTX_FRAME_RELATED_P (insn) = 1;
	  current_frame_info.used_enter = 1;

	  pattern = PATTERN (insn);

	  /* Also mark all 3 subexpressions as RTX_FRAME_RELATED_P. */
          if (GET_CODE (pattern) == PARALLEL)
            {
              int x;
              for (x = XVECLEN (pattern, 0); x--;)
		{
		  rtx part = XVECEXP (pattern, 0, x);

		  /* One of the insns in the ENTER pattern updates the
		     frame pointer.  If we do not actually need the frame
		     pointer in this function then this is a side effect
		     rather than a desired effect, so we do not mark that
		     insn as being related to the frame set up.  Doing this
		     allows us to compile the crash66.C test file in the
		     G++ testsuite.  */
		  if (! frame_pointer_needed
		      && GET_CODE (part) == SET
		      && SET_DEST (part) == hard_frame_pointer_rtx)
		    RTX_FRAME_RELATED_P (part) = 0;
		  else
		    RTX_FRAME_RELATED_P (part) = 1;
		}
            }
	}
      else
	{
	  insn = emit_insn (gen_movsi_push (frame_pointer_rtx));
          RTX_FRAME_RELATED_P (insn) = 1;

	  if (frame_pointer_needed)
	    {
	      insn = emit_insn (gen_movsi (frame_pointer_rtx, stack_pointer_rtx));
	      RTX_FRAME_RELATED_P (insn) = 1;
	    }
	}
    }

  /* Allocate the stack frame.  */
  if (current_frame_info.frame_size == 0)
    ; /* Nothing to do.  */
  else if (current_frame_info.save_fp
	   && current_frame_info.frame_size < ((1 << 10) - UNITS_PER_WORD))
    ; /* Nothing to do.  */
  else if (current_frame_info.frame_size <= 512)
    {
      insn = emit_insn (gen_add_to_stack
			 (GEN_INT (- (signed) current_frame_info.frame_size)));
      RTX_FRAME_RELATED_P (insn) = 1;
    }
  else
    {
      rtx tmp = gen_rtx_REG (Pmode, PROLOGUE_TMP_REGNUM);
      insn = emit_insn (gen_movsi (tmp, GEN_INT (current_frame_info.frame_size)));
      RTX_FRAME_RELATED_P (insn) = 1;
      insn = emit_insn (gen_subsi3 (stack_pointer_rtx, stack_pointer_rtx, tmp));
      RTX_FRAME_RELATED_P (insn) = 1;
    }

  if (crtl->profile)
    emit_insn (gen_blockage ());
}

/* Called after register allocation to add any instructions needed for the
   epilogue.  Using an epilogue insn is favored compared to putting all of the
   instructions in output_function_epilogue(), since it allows the scheduler
   to intermix instructions with the restores of the caller saved registers.
   In some cases, it might be necessary to emit a barrier instruction as the
   first insn to prevent such scheduling.  */
void
fr30_expand_epilogue (void)
{
  /* Perform the inversion operations of the prologue.  */
  gcc_assert (current_frame_info.initialised);

  /* Prevent scheduling and delay-slot filling (reorg/dbr) from hoisting
     accesses to stack locals past stack pointer deallocation (or into
     ret:d's delay slot), where an arriving interrupt would overwrite the
     freed frame before the access executes.  */
  if (current_frame_info.frame_size > 0
      || (current_frame_info.used_enter && frame_pointer_needed)
      || current_frame_info.pretend_size > 0)
    emit_insn (gen_blockage ());

  /* LEAVE is the exact inverse of ENTER, INCLUDING frame_size 0:
     ENTER 0 is the plain "push r14" prologue, LEAVE 0 the matching
     pop+dealloc.  Emit it whenever the prologue saved the frame
     pointer, regardless of frame size.  Stock pairs every ENTER with
     LEAVE (main 2657/2259; fcc never splits the pair); the old
     frame_size>0 gate left enter-0 functions on the manual
     "ld @r15+,r14; add N,r15" path.  */
  /* LEAVE iff ENTER ran (used_enter flag, set at expansion time) AND
     r14 was never allocated as scratch.  frame_pointer_needed is
     gcc's ONLY guarantee RA kept r14 unallocated; with
     !frame_pointer_needed RA may assign r14 to a callee-saved
     variable, the body clobbers the frame link, and leave computes
     r15 = r14_garbage + 4 and r14 = [garbage] (v10 gate: ret:d ->
     0x00000000, the rp-pop went wild).  The flag gives prologue/
     epilogue symmetry; frame_pointer_needed gives r14 integrity.  */
  if (current_frame_info.used_enter && frame_pointer_needed)
    {
      emit_insn (gen_leave_func ());
      current_frame_info.save_fp = 0;
      /* Pretend args are pushed BEFORE the saved registers, so their
	 dealloc stays after the register pops (below), untouched here.  */
    }
  else if (current_frame_info.frame_size > 0)
    {
      if (current_frame_info.frame_size <= 508)
	emit_insn (gen_add_to_stack
		   (GEN_INT (current_frame_info.frame_size)));
      else
	{
	  rtx tmp = gen_rtx_REG (Pmode, PROLOGUE_TMP_REGNUM);
	  emit_insn (gen_movsi (tmp, GEN_INT (current_frame_info.frame_size)));
	  emit_insn (gen_addsi3 (stack_pointer_rtx, stack_pointer_rtx, tmp));
	}
    }

  if (current_frame_info.save_fp)
    emit_insn (gen_movsi_pop (frame_pointer_rtx));

  /* Pop all the registers that were pushed.  */
  if (current_frame_info.save_rp)
    emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, RETURN_POINTER_REGNUM)));

  if (current_frame_info.gmask)
    {
      unsigned int lo = current_frame_info.gmask & 0x00ffu;
      unsigned int hi = current_frame_info.gmask & 0x7f00u;
      bool peel_for_retd = (!fr30_is_interrupt_func ()
			    && current_frame_info.pretend_size == 0
			    && optimize_function_for_speed_p (cfun));

      /* Restore call-saved regs in exact inverse order (low bank then high bank).
	 When optimizing for speed, peel the highest saved register off the final
	 ldm so dbr can slot `ld @r15+, rN` into ret:D's delay slot (interrupt-safe:
	 @r15 is read before r15 advances, and blockage still precedes stack dealloc).  */
      if (peel_for_retd && hi != 0 && popcount_hwi (hi) >= 2)
	{
	  int top = floor_log2 (hi);
	  fr30_emit_ldm (lo);
	  fr30_emit_ldm (hi & ~(1u << top));
	  emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, top)));
	}
      else if (peel_for_retd && hi == 0 && popcount_hwi (lo) >= 2)
	{
	  int top = floor_log2 (lo);
	  fr30_emit_ldm (lo & ~(1u << top));
	  emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, top)));
	}
      else
	{
	  fr30_emit_ldm (lo);
	  fr30_emit_ldm (hi);
	}
    }

  if (current_frame_info.pretend_size)
    emit_insn (gen_add_to_stack (GEN_INT (current_frame_info.pretend_size)));

  /* Reset state info for each function.  */
  current_frame_info = zero_frame_info;

  /* Interrupt handlers: restore the machine state in reverse order of
     the prologue pushes, then RETI.  */
  if (fr30_is_interrupt_func ())
    {
      emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, RETURN_POINTER_REGNUM)));
      emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, MD_LOW_REGNUM)));
      emit_insn (gen_movsi_pop (gen_rtx_REG (Pmode, MD_HIGH_REGNUM)));
      fr30_emit_ldm (0x3000);
      fr30_emit_ldm (0x00ff);
      emit_jump_insn (gen_return_from_interrupt ());
      return;
    }

  emit_jump_insn (gen_return_from_func ());
}

/* Do any needed setup for a variadic function.  We must create a register
   parameter block, and then copy any anonymous arguments, plus the last
   named argument, from registers into memory.  * copying actually done in
   fr30_expand_prologue().

   CUM has not been updated for the last named argument which has type TYPE
   and mode MODE, and we rely on this fact.  */
void
fr30_setup_incoming_varargs (cumulative_args_t arg_regs_used_so_far_v,
			     const function_arg_info &arg,
			     int *pretend_size,
			     int second_time ATTRIBUTE_UNUSED)
{
  CUMULATIVE_ARGS *arg_regs_used_so_far
    = get_cumulative_args (arg_regs_used_so_far_v);
  int size;

  if (!TYPE_NO_NAMED_ARGS_STDARG_P (TREE_TYPE (current_function_decl)))
    {
      /* All BLKmode values are passed by reference.  */
      gcc_assert (arg.mode != BLKmode);

      /* ??? This run-time test as well as the code inside the if
	 statement is probably unnecessary.  */
      if (targetm.calls.strict_argument_naming (arg_regs_used_so_far_v))
	/* If TARGET_STRICT_ARGUMENT_NAMING returns true, then the last named
	   arg must not be treated as an anonymous arg.  */
	/* ??? This is a pointer increment, which makes no sense.  */
	arg_regs_used_so_far += fr30_num_arg_regs (arg);
    }

  size = FR30_NUM_ARG_REGS - (* arg_regs_used_so_far);

  if (size <= 0)
    return;

  * pretend_size = (size * UNITS_PER_WORD);
}

/*}}}*/
/*{{{  Printing operands */

/* Print a memory address as an operand to reference that memory location.  */

void
fr30_print_operand_address (FILE *stream, rtx address)
{
  switch (GET_CODE (address))
    {
    case SYMBOL_REF:
      output_addr_const (stream, address);
      break;

    default:
      fprintf (stderr, "code = %x\n", GET_CODE (address));
      debug_rtx (address);
      output_operand_lossage ("fr30_print_operand_address: unhandled address");
      break;
    }
}

/* Print an operand.  */

void
fr30_print_operand (FILE *file, rtx x, int code)
{
  rtx x0;

  switch (code)
    {
    case '#':
      /* Output a :D if this instruction is delayed.  */
      if (dbr_sequence_length () != 0)
	fputs (":D", file);
      return;

    case 'p':
      /* Compute the register name of the second register in a hi/lo
	 register pair.  */
      if (GET_CODE (x) != REG)
	output_operand_lossage ("fr30_print_operand: unrecognized %%p code");
      else
	fprintf (file, "r%d", REGNO (x) + 1);
      return;

    case 'b':
      /* Convert GCC's comparison operators into FR30 comparison codes.  */
      switch (GET_CODE (x))
	{
	case EQ:  fprintf (file, "eq"); break;
	case NE:  fprintf (file, "ne"); break;
	case LT:  fprintf (file, "lt"); break;
	case LE:  fprintf (file, "le"); break;
	case GT:  fprintf (file, "gt"); break;
	case GE:  fprintf (file, "ge"); break;
	case LTU: fprintf (file, "c"); break;
	case LEU: fprintf (file, "ls"); break;
	case GTU: fprintf (file, "hi"); break;
	case GEU: fprintf (file, "nc");  break;
	default:
	  output_operand_lossage ("fr30_print_operand: unrecognized %%b code");
	  break;
	}
      return;

    case 'B':
      /* Convert GCC's comparison operators into the complimentary FR30
	 comparison codes.  */
      switch (GET_CODE (x))
	{
	case EQ:  fprintf (file, "ne"); break;
	case NE:  fprintf (file, "eq"); break;
	case LT:  fprintf (file, "ge"); break;
	case LE:  fprintf (file, "gt"); break;
	case GT:  fprintf (file, "le"); break;
	case GE:  fprintf (file, "lt"); break;
	case LTU: fprintf (file, "nc"); break;
	case LEU: fprintf (file, "hi"); break;
	case GTU: fprintf (file, "ls"); break;
	case GEU: fprintf (file, "c"); break;
	default:
	  output_operand_lossage ("fr30_print_operand: unrecognized %%B code");
	  break;
	}
      return;

    case 'A':
      /* Print a signed byte value as an unsigned value.  */
      if (GET_CODE (x) != CONST_INT)
	output_operand_lossage ("fr30_print_operand: invalid operand to %%A code");
      else
	{
	  HOST_WIDE_INT val;

	  val = INTVAL (x);

	  val &= 0xff;

	  fprintf (file, HOST_WIDE_INT_PRINT_DEC, val);
	}
      return;

    case 'H':
      /* Print a 16-bit constant as an unsigned 16-bit value (fits ldi:20).  */
      if (GET_CODE (x) != CONST_INT)
	output_operand_lossage ("fr30_print_operand: invalid operand to %%H code");
      else
	fprintf (file, HOST_WIDE_INT_PRINT_DEC,
		 (HOST_WIDE_INT) ((unsigned HOST_WIDE_INT) INTVAL (x) & 0xffff));
      return;

    case 'N':
      /* Print the FR60 bit-instruction nibble for a high-nibble mask
	 (0x10..0xF0): the mask shifted right by 4, 1..15.  */
      if (GET_CODE (x) != CONST_INT
	  || INTVAL (x) == 0
	  || (INTVAL (x) & 0x0f) != 0)
	output_operand_lossage ("fr30_print_operand: invalid operand to %%N code");
      else
	fprintf (file, HOST_WIDE_INT_PRINT_DEC, (HOST_WIDE_INT)
		 (((unsigned HOST_WIDE_INT) INTVAL (x) >> 4) & 0xf));
      return;

    case 'C':
      /* Print the FR60 BANDL nibble: the low nibble of an AND keep-mask
	 whose high nibble is all-ones (0xF0|u4 == mask).  */
      if (GET_CODE (x) != CONST_INT)
	output_operand_lossage ("fr30_print_operand: invalid operand to %%C code");
      else
	{
	  HOST_WIDE_INT keep = (HOST_WIDE_INT)
	    ((unsigned HOST_WIDE_INT) INTVAL (x) & 0xff);
	  if ((keep & 0xf0) != 0xf0 || (keep & 0x0f) == 0x0f)
	    output_operand_lossage ("fr30_print_operand: invalid operand to %%C code");
	  else
	    fprintf (file, HOST_WIDE_INT_PRINT_DEC, keep & 0xf);
	}
      return;

    case 'D':
      /* Print the FR60 BANDH nibble: the high nibble of an AND keep-mask
	 whose low nibble is all-ones ((u4<<4)|0x0F == mask).  */
      if (GET_CODE (x) != CONST_INT)
	output_operand_lossage ("fr30_print_operand: invalid operand to %%D code");
      else
	{
	  HOST_WIDE_INT keep = (HOST_WIDE_INT)
	    ((unsigned HOST_WIDE_INT) INTVAL (x) & 0xff);
	  if ((keep & 0x0f) != 0x0f || (keep >> 4) == 0xf)
	    output_operand_lossage ("fr30_print_operand: invalid operand to %%D code");
	  else
	    fprintf (file, HOST_WIDE_INT_PRINT_DEC,
		     (HOST_WIDE_INT)
		     (((unsigned HOST_WIDE_INT) keep >> 4) & 0xf));
	}
      return;

    case 'x':
      if (GET_CODE (x) != CONST_INT
	  || INTVAL (x) < 16
	  || INTVAL (x) > 32)
	output_operand_lossage ("fr30_print_operand: invalid %%x code");
      else
	fprintf (file, HOST_WIDE_INT_PRINT_DEC, INTVAL (x) - 16);
      return;

    case 'F':
      if (GET_CODE (x) != CONST_DOUBLE)
	output_operand_lossage ("fr30_print_operand: invalid %%F code");
      else
	{
	  char str[30];

	  real_to_decimal (str, CONST_DOUBLE_REAL_VALUE (x),
			   sizeof (str), 0, 1);
	  fputs (str, file);
	}
      return;

    case 0:
      /* Handled below.  */
      break;

    default:
      fprintf (stderr, "unknown code = %x\n", code);
      output_operand_lossage ("fr30_print_operand: unknown code");
      return;
    }

  switch (GET_CODE (x))
    {
    case REG:
      fputs (reg_names [REGNO (x)], file);
      break;

    case MEM:
      x0 = XEXP (x,0);

      switch (GET_CODE (x0))
	{
	case REG:
	  gcc_assert ((unsigned) REGNO (x0) < ARRAY_SIZE (reg_names));
	  fprintf (file, "@%s", reg_names [REGNO (x0)]);
	  break;

	case PLUS:
	  if (REG_P (XEXP (x0, 0)) && REG_P (XEXP (x0, 1)))
	    {
	      unsigned int r0 = REGNO (XEXP (x0, 0));
	      unsigned int r1 = REGNO (XEXP (x0, 1));
	      unsigned int other;

	      if (r0 == ACCUMULATOR_REGNUM && r1 <= STACK_POINTER_REGNUM)
		other = r1;
	      else if (r1 == ACCUMULATOR_REGNUM && r0 <= STACK_POINTER_REGNUM)
		other = r0;
	      else
		{
		  fprintf (stderr, "bad reg+reg INDEXed address:");
		  debug_rtx (x);
		  output_operand_lossage ("fr30_print_operand: unhandled MEM");
		  break;
		}
	      if (other >= ACCUMULATOR_REGNUM)
		fprintf (file, "@(r13, r%u)", other);
	      else
		fprintf (file, "@(r13, %s)", reg_names[other]);
	      break;
	    }
	  if (GET_CODE (XEXP (x0, 0)) != REG
	      || REGNO (XEXP (x0, 0)) < FRAME_POINTER_REGNUM
	      || REGNO (XEXP (x0, 0)) > STACK_POINTER_REGNUM
	      || GET_CODE (XEXP (x0, 1)) != CONST_INT)
	    {
	      fprintf (stderr, "bad INDEXed address:");
	      debug_rtx (x);
	      output_operand_lossage ("fr30_print_operand: unhandled MEM");
	    }
	  else if (REGNO (XEXP (x0, 0)) == FRAME_POINTER_REGNUM)
	    {
	      HOST_WIDE_INT val = INTVAL (XEXP (x0, 1));
	      machine_mode mem_mode = GET_MODE (x);
	      bool ok = false;

	      if ((mem_mode == SImode || mem_mode == SFmode)
		  && IN_RANGE (val, -(1 << 9), (1 << 9) - 4)
		  && (val & 3) == 0)
		ok = true;
	      else if (mem_mode == HImode
		       && IN_RANGE (val, -(1 << 8), (1 << 8) - 2)
		       && (val & 1) == 0)
		ok = true;
	      else if (mem_mode == QImode
		       && IN_RANGE (val, -(1 << 7), (1 << 7) - 1))
		ok = true;

	      if (!ok)
		{
		  fprintf (stderr, "frame INDEX out of range:");
		  debug_rtx (x);
		  output_operand_lossage ("fr30_print_operand: unhandled MEM");
		}
	      fprintf (file, "@(r14, #" HOST_WIDE_INT_PRINT_DEC ")", val);
	    }
	  else
	    {
	      HOST_WIDE_INT val = INTVAL (XEXP (x0, 1));
	      if (val < 0 || val > ((1 << 6) - 4))
		{
		  fprintf (stderr, "stack INDEX out of range:");
		  debug_rtx (x);
		  output_operand_lossage ("fr30_print_operand: unhandled MEM");
		}
	      fprintf (file, "@(r15, #" HOST_WIDE_INT_PRINT_DEC ")", val);
	    }
	  break;

	case SYMBOL_REF:
	  output_address (VOIDmode, x0);
	  break;

	default:
	  fprintf (stderr, "bad MEM code = %x\n", GET_CODE (x0));
	  debug_rtx (x);
	  output_operand_lossage ("fr30_print_operand: unhandled MEM");
	  break;
	}
      break;

    case CONST_DOUBLE :
      /* We handle SFmode constants here as output_addr_const doesn't.  */
      if (GET_MODE (x) == SFmode)
	{
	  long l;

	  REAL_VALUE_TO_TARGET_SINGLE (*CONST_DOUBLE_REAL_VALUE (x), l);
	  fprintf (file, "0x%08lx", l);
	  break;
	}

      /* FALLTHRU */
      /* Let output_addr_const deal with it.  */
    default:
      output_addr_const (file, x);
      break;
    }

  return;
}

/*}}}*/

/* Implements TARGET_FUNCTION_VALUE.  */

static rtx
fr30_function_value (const_tree valtype,
		     const_tree fntype_or_decli ATTRIBUTE_UNUSED,
		     bool outgoing ATTRIBUTE_UNUSED)
{
  return gen_rtx_REG (TYPE_MODE (valtype), RETURN_VALUE_REGNUM);
}

/* Implements TARGET_LIBCALL_VALUE.  */

static rtx
fr30_libcall_value (machine_mode mode,
		    const_rtx fun ATTRIBUTE_UNUSED)
{
  return gen_rtx_REG (mode, RETURN_VALUE_REGNUM);
}

/* Implements TARGET_FUNCTION_VALUE_REGNO_P.  */

static bool
fr30_function_value_regno_p (const unsigned int regno)
{
  return (regno == RETURN_VALUE_REGNUM);
}

/*{{{  Function arguments */

/* Return true if we should pass an argument on the stack rather than
   in registers.  */

static bool
fr30_must_pass_in_stack (const function_arg_info &arg)
{
  return arg.mode == BLKmode || arg.aggregate_type_p ();
}

/* Compute the number of word sized registers needed to hold function
   argument ARG.  */
static int
fr30_num_arg_regs (const function_arg_info &arg)
{
  if (targetm.calls.must_pass_in_stack (arg))
    return 0;

  int size = arg.promoted_size_in_bytes ();
  return (size + UNITS_PER_WORD - 1) / UNITS_PER_WORD;
}

/* Returns the number of bytes of argument registers required to hold *part*
   of argument ARG.  If the argument fits entirely in the argument registers,
   or entirely on the stack, then 0 is returned.  CUM is the number of
   argument registers already used by earlier parameters to the function.  */

static int
fr30_arg_partial_bytes (cumulative_args_t cum_v, const function_arg_info &arg)
{
  CUMULATIVE_ARGS *cum = get_cumulative_args (cum_v);

  /* Unnamed arguments, i.e. those that are prototyped as ...
     are always passed on the stack.
     Also check here to see if all the argument registers are full.  */
  if (!arg.named || *cum >= FR30_NUM_ARG_REGS)
    return 0;

  /* Work out how many argument registers would be needed if this
     parameter were to be passed entirely in registers.  If there
     are sufficient argument registers available (or if no registers
     are needed because the parameter must be passed on the stack)
     then return zero, as this parameter does not require partial
     register, partial stack space.  */
  if (*cum + fr30_num_arg_regs (arg) <= FR30_NUM_ARG_REGS)
    return 0;

  return (FR30_NUM_ARG_REGS - *cum) * UNITS_PER_WORD;
}

static rtx
fr30_function_arg (cumulative_args_t cum_v, const function_arg_info &arg)
{
  CUMULATIVE_ARGS *cum = get_cumulative_args (cum_v);

  if (!arg.named
      || fr30_must_pass_in_stack (arg)
      || *cum >= FR30_NUM_ARG_REGS)
    return NULL_RTX;
  else
    return gen_rtx_REG (arg.mode, *cum + FIRST_ARG_REGNUM);
}

/* Implement TARGET_FUNCTION_ARG_ADVANCE.  */
static void
fr30_function_arg_advance (cumulative_args_t cum,
			   const function_arg_info &arg)
{
  if (arg.named)
    *get_cumulative_args (cum) += fr30_num_arg_regs (arg);
}

/*}}}*/
/*{{{  Operand predicates */

#ifndef Mmode
#define Mmode machine_mode
#endif

/* Returns true iff all the registers in the operands array
   are in descending or ascending order.  */
int
fr30_check_multiple_regs (rtx *operands, int num_operands, int descending)
{
  if (descending)
    {
      unsigned int prev_regno = 0;

      while (num_operands --)
	{
	  if (GET_CODE (operands [num_operands]) != REG)
	    return 0;

	  if (REGNO (operands [num_operands]) < prev_regno)
	    return 0;

	  prev_regno = REGNO (operands [num_operands]);
	}
    }
  else
    {
      unsigned int prev_regno = CONDITION_CODE_REGNUM;

      while (num_operands --)
	{
	  if (GET_CODE (operands [num_operands]) != REG)
	    return 0;

	  if (REGNO (operands [num_operands]) > prev_regno)
	    return 0;

	  prev_regno = REGNO (operands [num_operands]);
	}
    }

  return 1;
}

/* Validate a PARALLEL RTL representing FR30 stm0/stm1.  */
bool
fr30_stm_operation_p (rtx op)
{
  if (GET_CODE (op) != PARALLEL)
    return false;
  int count = XVECLEN (op, 0);
  if (count < 3 || count > 9)
    return false;
  int n = count - 1;

  rtx elt0 = XVECEXP (op, 0, 0);
  if (GET_CODE (elt0) != SET
      || !REG_P (SET_DEST (elt0))
      || REGNO (SET_DEST (elt0)) != STACK_POINTER_REGNUM
      || GET_CODE (SET_SRC (elt0)) != PLUS
      || !REG_P (XEXP (SET_SRC (elt0), 0))
      || REGNO (XEXP (SET_SRC (elt0), 0)) != STACK_POINTER_REGNUM
      || !CONST_INT_P (XEXP (SET_SRC (elt0), 1))
      || INTVAL (XEXP (SET_SRC (elt0), 1)) != -4 * n)
    return false;

  int bank = -1;
  int prev = 15;
  for (int i = 1; i < count; i++)
    {
      rtx e = XVECEXP (op, 0, i);
      if (GET_CODE (e) != SET
	  || !MEM_P (SET_DEST (e))
	  || GET_MODE (SET_DEST (e)) != SImode
	  || !REG_P (SET_SRC (e))
	  || GET_MODE (SET_SRC (e)) != SImode)
	return false;
      rtx addr = XEXP (SET_DEST (e), 0);
      if (GET_CODE (addr) != PLUS
	  || !REG_P (XEXP (addr, 0))
	  || REGNO (XEXP (addr, 0)) != STACK_POINTER_REGNUM
	  || !CONST_INT_P (XEXP (addr, 1))
	  || INTVAL (XEXP (addr, 1)) != -4 * i)
	return false;
      int r = (int) REGNO (SET_SRC (e));
      if (r >= 15 || r >= prev)
	return false;
      int b = (r >= 8) ? 1 : 0;
      if (bank == -1)
	bank = b;
      else if (bank != b)
	return false;
      prev = r;
    }
  return true;
}

/* Validate a PARALLEL RTL representing FR30 ldm0/ldm1.  */
bool
fr30_ldm_operation_p (rtx op)
{
  if (GET_CODE (op) != PARALLEL)
    return false;
  int count = XVECLEN (op, 0);
  if (count < 3 || count > 9)
    return false;
  int n = count - 1;

  rtx elt0 = XVECEXP (op, 0, 0);
  if (GET_CODE (elt0) != SET
      || !REG_P (SET_DEST (elt0))
      || REGNO (SET_DEST (elt0)) != STACK_POINTER_REGNUM
      || GET_CODE (SET_SRC (elt0)) != PLUS
      || !REG_P (XEXP (SET_SRC (elt0), 0))
      || REGNO (XEXP (SET_SRC (elt0), 0)) != STACK_POINTER_REGNUM
      || !CONST_INT_P (XEXP (SET_SRC (elt0), 1))
      || INTVAL (XEXP (SET_SRC (elt0), 1)) != 4 * n)
    return false;

  int bank = -1;
  int prev = -1;
  for (int i = 1; i < count; i++)
    {
      rtx e = XVECEXP (op, 0, i);
      if (GET_CODE (e) != SET
	  || !REG_P (SET_DEST (e))
	  || GET_MODE (SET_DEST (e)) != SImode
	  || !MEM_P (SET_SRC (e))
	  || GET_MODE (SET_SRC (e)) != SImode)
	return false;
      rtx addr = XEXP (SET_SRC (e), 0);
      if (i == 1)
	{
	  if (!REG_P (addr) || REGNO (addr) != STACK_POINTER_REGNUM)
	    return false;
	}
      else
	{
	  if (GET_CODE (addr) != PLUS
	      || !REG_P (XEXP (addr, 0))
	      || REGNO (XEXP (addr, 0)) != STACK_POINTER_REGNUM
	      || !CONST_INT_P (XEXP (addr, 1))
	      || INTVAL (XEXP (addr, 1)) != 4 * (i - 1))
	    return false;
	}
      int r = (int) REGNO (SET_DEST (e));
      if (r >= 15 || r <= prev)
	return false;
      int b = (r >= 8) ? 1 : 0;
      if (bank == -1)
	bank = b;
      else if (bank != b)
	return false;
      prev = r;
    }
  return true;
}

const char *
fr30_output_stm (rtx op)
{
  static char buf[64];
  int count = XVECLEN (op, 0);
  int first_reg = (int) REGNO (SET_SRC (XVECEXP (op, 0, count - 1)));
  int pos = snprintf (buf, sizeof (buf), "stm%d\t(", first_reg >= 8 ? 1 : 0);
  /* Print in ascending order using canonical rN names (gas rejects ac/fp).  */
  for (int i = count - 1; i >= 1; i--)
    {
      int r = (int) REGNO (SET_SRC (XVECEXP (op, 0, i)));
      pos += snprintf (buf + pos, sizeof (buf) - pos, "%sr%d",
		       (i < count - 1) ? ", " : "", r);
    }
  snprintf (buf + pos, sizeof (buf) - pos, ")");
  return buf;
}

const char *
fr30_output_ldm (rtx op)
{
  static char buf[64];
  int count = XVECLEN (op, 0);
  int first_reg = (int) REGNO (SET_DEST (XVECEXP (op, 0, 1)));
  int pos = snprintf (buf, sizeof (buf), "ldm%d\t(", first_reg >= 8 ? 1 : 0);
  for (int i = 1; i < count; i++)
    {
      int r = (int) REGNO (SET_DEST (XVECEXP (op, 0, i)));
      pos += snprintf (buf + pos, sizeof (buf) - pos, "%sr%d",
		       (i > 1) ? ", " : "", r);
    }
  snprintf (buf + pos, sizeof (buf) - pos, ")");
  return buf;
}

int
fr30_const_double_is_zero (rtx operand)
{
  if (operand == NULL || GET_CODE (operand) != CONST_DOUBLE)
    return 0;

  return real_equal (CONST_DOUBLE_REAL_VALUE (operand), &dconst0);
}

/* Return true if MEM is an @(r13, rA) indexed memory reference where
   the non-r13 register is REGNO_A.  */

bool
fr30_r13_indexed_mem_with_reg_p (rtx mem, unsigned int regno_a)
{
  if (!MEM_P (mem))
    return false;
  rtx addr = XEXP (mem, 0);
  if (GET_CODE (addr) != PLUS)
    return false;
  rtx op0 = XEXP (addr, 0);
  rtx op1 = XEXP (addr, 1);
  if (!REG_P (op0) || !REG_P (op1))
    return false;
  unsigned int r0 = REGNO (op0);
  unsigned int r1 = REGNO (op1);
  return ((r0 == ACCUMULATOR_REGNUM && r1 == regno_a)
	  || (r1 == ACCUMULATOR_REGNUM && r0 == regno_a));
}

/* Return a copy of MEM with its address replaced by (plus (reg:SI 13) REG_B),
   preserving volatility, alias set, alignment, and other MEM attributes.  */

rtx
fr30_replace_r13_indexed_mem (rtx mem, rtx reg_b)
{
  rtx new_addr = gen_rtx_PLUS (SImode,
			       gen_rtx_REG (SImode, ACCUMULATOR_REGNUM),
			       reg_b);
  return replace_equiv_address_nv (mem, new_addr);
}

/* Return true if, starting right after AFTER_INSN in the same basic block,
   there is a CALL_INSN within 4 instructions calling @(reg REGNO) with no
   intervening reference to REGNO, and REGNO is eligible for call12 relaxation
   (either already in {r0..r3, r12, r13} or dead after the call and not an arg).  */

bool
fr30_call_uses_reg_soon_p (rtx_insn *after_insn, unsigned int regno)
{
  if (regno > 14)
    return false;

  rtx reg = gen_rtx_REG (SImode, regno);
  rtx_insn *cur = next_nonnote_nondebug_insn_bb (after_insn);
  for (int steps = 0; cur != NULL && steps < 5; steps++)
    {
      if (CALL_P (cur))
	{
	  rtx pat = PATTERN (cur);
	  if (GET_CODE (pat) != PARALLEL || XVECLEN (pat, 0) < 1)
	    return false;
	  rtx call_exp = XVECEXP (pat, 0, 0);
	  if (GET_CODE (call_exp) == SET)
	    call_exp = SET_SRC (call_exp);
	  if (GET_CODE (call_exp) != CALL)
	    return false;
	  rtx mem = XEXP (call_exp, 0);
	  if (!MEM_P (mem) || !REG_P (XEXP (mem, 0))
	      || REGNO (XEXP (mem, 0)) != regno)
	    return false;
	  if (CALL_INSN_FUNCTION_USAGE (cur)
	      && reg_overlap_mentioned_p (reg, CALL_INSN_FUNCTION_USAGE (cur)))
	    return false;
	  /* Do not disturb callee-saved hoisted targets that stay live after the call.  */
	  if (((1u << regno) & 0x30ffu) == 0
	      && !find_regno_note (cur, REG_DEAD, regno))
	    return false;
	  return true;
	}
      if (!NONJUMP_INSN_P (cur))
	return false;
      if (reg_overlap_mentioned_p (reg, PATTERN (cur)))
	return false;
      cur = next_nonnote_nondebug_insn_bb (cur);
    }
  return false;
}

/* If OLD_REGNO is a non-relaxable call register (r4..r7 or dead r8..r14) not
   passed as an argument in CALL_INSN, return a dead caller-clobbered relaxable
   register in {r12, r1, r2, r3, r13} (at peephole entry), or -1 if none.  */

int
fr30_find_relaxable_call_reg (rtx_insn *call_insn, unsigned int old_regno)
{
  if (((1u << old_regno) & 0x300fu) != 0 || old_regno > 14)
    return -1;
  if (!CALL_P (call_insn))
    return -1;
  rtx old_reg = gen_rtx_REG (SImode, old_regno);
  if (CALL_INSN_FUNCTION_USAGE (call_insn)
      && reg_overlap_mentioned_p (old_reg, CALL_INSN_FUNCTION_USAGE (call_insn)))
    return -1;

  static const unsigned int cands[] = { 12, 1, 2, 3, 13 };
  for (unsigned int i = 0; i < ARRAY_SIZE (cands); i++)
    {
      unsigned int r = cands[i];
      if (!peep2_regno_dead_p (0, r) || !peep2_regno_dead_p (2, r))
	continue;
      if (CALL_INSN_FUNCTION_USAGE (call_insn)
	  && reg_overlap_mentioned_p (gen_rtx_REG (SImode, r),
				      CALL_INSN_FUNCTION_USAGE (call_insn)))
	continue;
      return (int) r;
    }
  return -1;
}

/* Preserve CALL_INSN_FUNCTION_USAGE, flags, and call notes when peephole2
   replaces a CALL_INSN with a rewritten register operand.  */

void
fr30_copy_call_metadata (rtx_insn *old_call, rtx_insn *new_call)
{
  CALL_INSN_FUNCTION_USAGE (new_call) = CALL_INSN_FUNCTION_USAGE (old_call);
  SIBLING_CALL_P (new_call) = SIBLING_CALL_P (old_call);
  FAKE_CALL_P (new_call) = FAKE_CALL_P (old_call);
  RTL_CONST_CALL_P (new_call) = RTL_CONST_CALL_P (old_call);
  RTL_PURE_CALL_P (new_call) = RTL_PURE_CALL_P (old_call);
  RTL_LOOPING_CONST_OR_PURE_CALL_P (new_call)
    = RTL_LOOPING_CONST_OR_PURE_CALL_P (old_call);
  for (rtx note = REG_NOTES (old_call); note; note = XEXP (note, 1))
    {
      enum reg_note kind = REG_NOTE_KIND (note);
      if (kind == REG_NORETURN || kind == REG_EH_REGION
	  || kind == REG_CALL_DECL || kind == REG_ARGS_SIZE)
	add_reg_note (new_call, kind, XEXP (note, 0));
    }
}

/* Return true if the condition codes written by AFTER_CMP are consumed ONLY
   by an EQ or NE conditional branch in the same basic block, and are dead
   after that branch (so V, C, and N are never read).  Used by post-RA
   peephole2 to fold `addn/addn2/subn/or/eor/shift; cmp #0` into a single
   Z-setting ALU instruction.  */

bool
fr30_cc_used_only_for_eqne_p (rtx_insn *after_cmp)
{
  rtx cc_reg = gen_rtx_REG (CCmode, CONDITION_CODE_REGNUM);
  rtx_insn *cur = next_nonnote_nondebug_insn_bb (after_cmp);
  for (int steps = 0; cur != NULL && steps < 8; steps++)
    {
      if (JUMP_P (cur))
	{
	  rtx pat = PATTERN (cur);
	  if (GET_CODE (pat) != SET || SET_DEST (pat) != pc_rtx)
	    return false;
	  rtx src = SET_SRC (pat);
	  if (GET_CODE (src) != IF_THEN_ELSE)
	    return false;
	  rtx cond = XEXP (src, 0);
	  if (GET_CODE (cond) != EQ && GET_CODE (cond) != NE)
	    return false;
	  if (!REG_P (XEXP (cond, 0))
	      || REGNO (XEXP (cond, 0)) != CONDITION_CODE_REGNUM
	      || XEXP (cond, 1) != const0_rtx)
	    return false;
	  return find_regno_note (cur, REG_DEAD, CONDITION_CODE_REGNUM) != NULL_RTX;
	}
      if (!NONJUMP_INSN_P (cur))
	return false;
      if (reg_overlap_mentioned_p (cc_reg, PATTERN (cur)))
	return false;
      cur = next_nonnote_nondebug_insn_bb (cur);
    }
  return false;
}

/*}}}*/
/*{{{  Instruction Output Routines  */

/* Output a double word move.
   It must be REG<-REG, REG<-MEM, MEM<-REG or REG<-CONST.
   On the FR30 we are constrained by the fact that it does not
   support offsetable addresses, and so we have to load the
   address of the second word into the second destination register
   before we can use it.  */

rtx_insn *
fr30_move_double (rtx * operands)
{
  rtx src  = operands[1];
  rtx dest = operands[0];
  enum rtx_code src_code = GET_CODE (src);
  enum rtx_code dest_code = GET_CODE (dest);
  machine_mode mode = GET_MODE (dest);

  start_sequence ();

  if (dest_code == REG)
    {
      if (src_code == REG)
	{
	  int reverse = (REGNO (dest) == REGNO (src) + 1);

	  /* We normally copy the low-numbered register first.  However, if
	     the first register of operand 0 is the same as the second register
	     of operand 1, we must copy in the opposite order.  */
	  emit_insn (gen_rtx_SET (operand_subword (dest, reverse, TRUE, mode),
				  operand_subword (src,  reverse, TRUE, mode)));

	  emit_insn
	    (gen_rtx_SET (operand_subword (dest, !reverse, TRUE, mode),
			  operand_subword (src,  !reverse, TRUE, mode)));
	}
      else if (src_code == MEM)
	{
	  rtx addr = XEXP (src, 0);
	  rtx dest0 = operand_subword (dest, 0, TRUE, mode);
	  rtx dest1 = operand_subword (dest, 1, TRUE, mode);
	  rtx new_mem;

	  gcc_assert (GET_CODE (addr) == REG);

	  /* Copy the address before clobbering it.  See PR 34174.  */
	  emit_insn (gen_rtx_SET (dest1, addr));
	  emit_insn (gen_rtx_SET (dest0, adjust_address (src, SImode, 0)));
	  emit_insn (gen_rtx_SET (dest1, plus_constant (SImode, dest1,
							UNITS_PER_WORD)));

	  new_mem = gen_rtx_MEM (SImode, dest1);
	  MEM_COPY_ATTRIBUTES (new_mem, src);

	  emit_insn (gen_rtx_SET (dest1, new_mem));
	}
      else if (src_code == CONST_INT || src_code == CONST_DOUBLE)
	{
	  rtx words[2];
	  split_double (src, &words[0], &words[1]);
	  emit_insn (gen_rtx_SET (operand_subword (dest, 0, TRUE, mode),
				  words[0]));

	  emit_insn (gen_rtx_SET (operand_subword (dest, 1, TRUE, mode),
				  words[1]));
	}
    }
  else if (src_code == REG && dest_code == MEM)
    {
      rtx addr = XEXP (dest, 0);
      rtx src0;
      rtx src1;

      gcc_assert (GET_CODE (addr) == REG);

      src0 = operand_subword (src, 0, TRUE, mode);
      src1 = operand_subword (src, 1, TRUE, mode);

      emit_move_insn (adjust_address (dest, SImode, 0), src0);

      if (REGNO (addr) == STACK_POINTER_REGNUM
	  || REGNO (addr) == FRAME_POINTER_REGNUM)
	emit_insn (gen_rtx_SET (adjust_address (dest, SImode, UNITS_PER_WORD),
				src1));
      else
	{
	  rtx new_mem;
	  rtx scratch_reg_r0 = gen_rtx_REG (SImode, 0);

	  /* We need a scratch register to hold the value of 'address + 4'.
	     We use r0 for this purpose. It is used for example for long
	     jumps and is already marked to not be used by normal register
	     allocation.  */
	  emit_insn (gen_movsi_internal (scratch_reg_r0, addr));
	  emit_insn (gen_addsi_small_int (scratch_reg_r0, scratch_reg_r0,
					  GEN_INT (UNITS_PER_WORD)));
	  new_mem = gen_rtx_MEM (SImode, scratch_reg_r0);
	  MEM_COPY_ATTRIBUTES (new_mem, dest);
	  emit_move_insn (new_mem, src1);
	  emit_insn (gen_blockage ());
	}
    }
  else
    /* This should have been prevented by the constraints on movdi_insn.  */
    gcc_unreachable ();

  rtx_insn *val = end_sequence ();

  return val;
}

/* Implement TARGET_FRAME_POINTER_REQUIRED.  */

bool
fr30_frame_pointer_required (void)
{
  return (flag_omit_frame_pointer == 0 || crtl->args.pretend_args_size > 0);
}

/*}}}*/
/*{{{  Trampoline Output Routines  */

/* Implement TARGET_ASM_TRAMPOLINE_TEMPLATE.
   On the FR30, the trampoline is:

   nop
   ldi:32 STATIC, r12
   nop
   ldi:32 FUNCTION, r0
   jmp    @r0

   The no-ops are to guarantee that the static chain and final
   target are 32 bit aligned within the trampoline.  That allows us to
   initialize those locations with simple SImode stores.   The alternative
   would be to use HImode stores.  */

static void
fr30_asm_trampoline_template (FILE *f)
{
  fprintf (f, "\tnop\n");
  fprintf (f, "\tldi:32\t#0, %s\n", reg_names [STATIC_CHAIN_REGNUM]);
  fprintf (f, "\tnop\n");
  fprintf (f, "\tldi:32\t#0, %s\n", reg_names [COMPILER_SCRATCH_REGISTER]);
  fprintf (f, "\tjmp\t@%s\n", reg_names [COMPILER_SCRATCH_REGISTER]);
}

/* Implement TARGET_TRAMPOLINE_INIT.  */

static void
fr30_trampoline_init (rtx m_tramp, tree fndecl, rtx chain_value)
{
  rtx fnaddr = XEXP (DECL_RTL (fndecl), 0);
  rtx mem;

  emit_block_move (m_tramp, assemble_trampoline_template (),
		   GEN_INT (TRAMPOLINE_SIZE), BLOCK_OP_NORMAL);

  mem = adjust_address (m_tramp, SImode, 4);
  emit_move_insn (mem, chain_value);
  mem = adjust_address (m_tramp, SImode, 12);
  emit_move_insn (mem, fnaddr);
}

/*}}}*/
/* Local Variables: */
/* folded-file: t   */
/* End:		    */
