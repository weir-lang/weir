// corpus.md §5.K.208 R-loan-operand-taken-by-a-replace-waits-no-more ❌ R-Loan: `replace(&mut l.m, &mut l.n)` puts a borrow of `l.n` in `l.m`; the loan is taken once the call has it, so the read of `l.n` ends it and the write through `l.m` is told of
// Found by breaking the self-hosted check: without what `Lending::settles` (excl.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Loan @19
//~ ERROR R-Loan @23
//~ UNCHECKED violation object-liveness
struct L: destruct {
    n: Box[home] Int,
    m: &mut Box[home] Int,
    p: &Int,}
fn wr<A: drops {Alloc}
>[Alloc: Alloc](a: &mut A, b: A) -> Unit {
    let __old1 = replace(&mut *a, b);
    destroy __old1
}
fn main[Alloc: Alloc]() -> Int {
    let c = 0;
    let y = new[Alloc] (2);
    let l = L { n: new[Alloc] (1), m: &mut y, p: &c };
    let _r = replace(&mut l.m, &mut l.n);
    let __t3 = {
        let q = &*l.n;
        let __t1 = new[Alloc] (9);
        let __old2 = replace(&mut *l.m, __t1);
        destroy __old2;
        *q
    };
    destroy l;
    destroy y;
    __t3
}
