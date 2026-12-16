/* { dg-do compile } */
/* { dg-options "-Os" } */
/* Regression test: FR60 unsigned 32-bit division and modulo must each emit
   exactly 32 DIV1 steps (not 30 / 29).  */

unsigned int
do_udiv (unsigned int a, unsigned int b)
{
  return a / b;
}

unsigned int
do_umod (unsigned int a, unsigned int b)
{
  return a % b;
}

unsigned int
do_udivmod (unsigned int a, unsigned int b, unsigned int *rem)
{
  *rem = a % b;
  return a / b;
}

/* 32 div1 steps x 3 functions = 96 total.  */
/* { dg-final { scan-assembler-times "\tdiv1\t" 96 } } */
