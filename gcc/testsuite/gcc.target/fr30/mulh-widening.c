/* Verify FR60 HI/QI and QI/QI widening multiplies emit 4-cycle mulh/muluh
   without redundant extsh/extuh on the HImode operand, while keeping s8 * u16
   on full 32-bit mul (since u16 >= 32768 overflows signed 16-bit).  */
/* { dg-do compile } */
/* { dg-options "-Os" } */

int mul_s8_s8 (signed char a, signed char b)
{
  return (int) a * (int) b;
}

int mul_s8_s16 (signed char a, short b)
{
  return (int) a * (int) b;
}

int mul_s16_s8 (short a, signed char b)
{
  return (int) a * (int) b;
}

unsigned int mul_u8_u8 (unsigned char a, unsigned char b)
{
  return (unsigned int) a * (unsigned int) b;
}

unsigned int mul_u8_u16 (unsigned char a, unsigned short b)
{
  return (unsigned int) a * (unsigned int) b;
}

unsigned int mul_u16_u8 (unsigned short a, unsigned char b)
{
  return (unsigned int) a * (unsigned int) b;
}

int mul_u8_s16 (unsigned char a, short b)
{
  return (int) a * (int) b;
}

int mul_s16_u8 (short a, unsigned char b)
{
  return (int) a * (int) b;
}

int mul_s8_u16_must_be_32bit (signed char a, unsigned short b)
{
  return (int) a * (int) b;
}

/* { dg-final { scan-assembler-times "\\tmulh\\t" 5 } } */
/* { dg-final { scan-assembler-times "\\tmuluh\\t" 3 } } */
/* { dg-final { scan-assembler-times "\\tmul\\t" 1 } } */
/* { dg-final { scan-assembler-not "\\textsh\\t" } } */
