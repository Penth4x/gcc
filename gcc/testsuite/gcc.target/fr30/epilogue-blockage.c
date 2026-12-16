/* { dg-do compile } */
/* { dg-options "-Os" } */
/* Verify fr30_expand_epilogue emits a scheduling/dbr blockage before stack
   deallocation so late reads of stack locals cannot be hoisted past addsp
   (or into ret:d delay slot).  */
extern void fill_pair(long long *p);
extern void fill_buf(int *p, int a, int b, int c, int d);

long long late_stack_read_64(int a) {
    long long v;
    fill_pair(&v);
    return v;
}

int late_stack_read_big(int a, int b, int c, int d, int e) {
    int buf[20];
    fill_buf(buf, a, b, c, d);
    fill_buf(&e, a, b, c, d);
    return buf[18] + e;
}
/* { dg-final { scan-assembler-not "ret:D\n\tld" } } */
