/* { dg-do compile } */
/* { dg-options "-O2 -fomit-frame-pointer" } */
/* Verify callee-saved r14 (!frame_pointer_needed) folds into stm1 when
   high-bank registers are saved, and speed-mode epilogues peel the top
   register pop into ret:D's delay slot.  */

extern int helper (int, int, int, int);

int
fold_r14_and_peel_retd (int *a, int *b, int *c, int *d, int *e, int n)
{
  int s = 0;
  for (int i = 0; i < n; i++)
    {
      s += helper (*a, *b, *c, *d);
      s += *e;
      a++;
      b++;
      c++;
      d++;
      e++;
    }
  return s;
}
/* { dg-final { scan-assembler "stm1\t\\(.*r14\\)" } } */
/* { dg-final { scan-assembler "ret:D\n\tld\t@r15\\+, fp" } } */
