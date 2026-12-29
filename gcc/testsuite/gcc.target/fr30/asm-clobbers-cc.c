/* { dg-do compile } */
/* { dg-options "-Os" } */
/* Regression test: inline asm must implicitly clobber CC (reg 16) via
   TARGET_MD_ASM_ADJUST so sched2 cannot hoist a compare across an asm block
   (such as FR60 div0u/div1) that omits an explicit "cc" clobber.  */

unsigned int
asm_cc_clobber_guard (unsigned int a, unsigned int b, unsigned int *rem)
{
  unsigned int q, r;
  __asm__ ("mov %2, mdl\n\tdiv0u %3\n\tmov mdl, %0\n\tmov mdh, %1"
	   : "=r" (q), "=r" (r)
	   : "r" (a), "r" (b));
  if (rem)
    *rem = r;
  return q;
}
/* cmp 0, r6 must stay AFTER the asm (div0u), never hoisted before mov r4, mdl.  */
/* { dg-final { scan-assembler "mov mdh,\[^\n\]*\n#NO_APP\n\tcmp\t0" } } */
