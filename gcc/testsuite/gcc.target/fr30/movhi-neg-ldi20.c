/* { dg-do compile } */
/* { dg-options "-Os" } */
/* Verify negative HImode constants (e.g. signed 16x16 mulh coefficients)
   are loaded via 4-byte ldi:20 #0xffXX instead of 6-byte ldi:32 0xffffffXX.  */

int
ccm_neg_mulh (short a, short b)
{
  return (int) a * (int) (short) -70 + (int) b * (int) (short) -121;
}

void
store_neg_hi (short *p)
{
  *p = -300;
}
/* { dg-final { scan-assembler-not "ldi:32" } } */
/* { dg-final { scan-assembler "ldi:20" } } */
