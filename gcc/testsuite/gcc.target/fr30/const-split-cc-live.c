/* { dg-do compile } */
/* { dg-options "-Os" } */
/* Regression test: large constant synthesis via ldi:8 + lsl2 clobbers CC.
   When CC is live between a compare and its conditional branch, the constant
   load must remain ldi:32 (not ldi:8 + lsl2) so the branch condition is not
   clobbered and optimized away.  */

unsigned int
round_halfway (unsigned int al)
{
  if (al & 0x10000000u)
    {
      unsigned int add = ((al << 4) != 0) ? 0x20000000u : (al & 0x20000000u);
      return al + add;
    }
  return al;
}

unsigned int
round_neg_const (unsigned int al)
{
  if (al & 0x10000000u)
    {
      unsigned int add = ((al << 4) != 0) ? 0x80000000u : (al & 0x80000000u);
      return al + add;
    }
  return al;
}

/* Both functions must preserve the (al << 4) shift test and must NOT
   clobber CC with lsl2 right before the branch.  */
/* { dg-final { scan-assembler-times "lsl\t4," 2 } } */
