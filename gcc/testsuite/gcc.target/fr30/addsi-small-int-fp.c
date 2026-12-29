/* { dg-do compile } */
/* { dg-options "-O2 -fomit-frame-pointer" } */
/* Regression test for b087ba2e5: addsi_small_int must match HARD_FRAME_POINTER
   (r14) once reload_completed is true, so post-reload passes (cprop_hardreg)
   propagating r14 into (set r14 (plus r14 small_int)) do not fall through to
   earlyclobber *addsi_for_reload and ICE in extract_constrain_insn.  */

extern int sink (int, int, int, int);

int
addsi_small_int_on_r14 (int *a, int *b, int *c, int *d, int *e, int n)
{
  int s = 0;
  for (int i = 0; i < n; i++)
    {
      s += sink (*a, *b, *c, *d);
      s += *e;
      a++;
      b++;
      c++;
      d++;
      e++;
    }
  return s;
}

int
addsi_small_int_explicit_r14 (int a, int b)
{
  register int x __asm__ ("r14") = a + b;
  __asm__ volatile ("" : "+r" (x));
  x += 4;
  __asm__ volatile ("" : "+r" (x));
  return x;
}
/* { dg-final { scan-assembler "addn\\t4, fp" } } */
