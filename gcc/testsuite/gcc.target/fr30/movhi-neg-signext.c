/* { dg-do compile } */
/* { dg-options "-O2" } */
/* Regression test for a69dc5b62 + LOAD_EXTEND_OP: sign-extension of negative
   short constants (loaded via 4-byte ldi:20 #%H1) and signed char/short loads
   from memory must still emit explicit extsb/extsh, while unsigned halfword
   loads must not emit redundant extuh.  */

extern void observe (short *p);

int
signext_neg_short_across_call (int n)
{
  short s = -5;
  int sum = 0;
  for (int i = 0; i < n; i++)
    {
      observe (&s);
      int x = s;
      sum += x;
    }
  return sum;
}

int
signed_char_load_lt_zero (const signed char *p)
{
  return (*p < 0) ? 1 : 0;
}

int
signed_char_load_add (const signed char *p, int x)
{
  return (int) *p + x;
}

unsigned int
no_redundant_extuh (const unsigned short *p)
{
  return (unsigned int) *p + 1u;
}
/* { dg-final { scan-assembler "extsh" } } */
/* { dg-final { scan-assembler "extsb" } } */
/* { dg-final { scan-assembler-not "extuh" } } */
