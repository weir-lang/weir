// corpus.md §5.K.208 R-loan-op-handed-what-the-state-reserves ❌ R-Loan, R-Escape: `viaop` is handed a borrow through `h.t` and one through `h.w` in one struct, and hands it to an op that may keep both
// Found by breaking the self-hosted check: without what `reserves` (origin.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Escape @39
//~ ERROR R-Loan @39
//~ ERROR R-Escape @40
//~ UNCHECKED outcome
struct T: destruct {
    p: &Int,}
struct U: destruct {
    t: &mut T,
    w: &mut Box[home] Int,}
fn fU[Alloc: Alloc](s: &mut U) -> Int {
    let __t1 = new[Alloc] (9);
    let __old2 = replace(&mut *s.w, __t1);
    destroy __old2;
    *s.t.p
}
fn peek(x: &mut Box[_] Int) -> &Int { &**x }
struct Gp: destruct {
    a: &mut &Int,
    b: &Int,}
fn g1g<A: drops {}
>() -> Unit {}
fn g1gi<A: drops {}
>() -> Unit {}
effect Fx {
    tail op st(g: Gp) -> Unit;
    tail op stm(g: &mut Gp) -> Unit;}
handler Hf for Fx {
    tail st(g: Gp) {}
    tail stm(g: &mut Gp) {}
}
fn viaop[Fx: Fx](g: Gp) -> Unit { Fx.st(g) }
fn main[Alloc: Alloc]() -> Int {
    let x = new[Alloc] (1);
    let z = 0;
    let t = T { p: &z };
    let h = U { t: &mut t, w: &mut x };
    with __h1 = Hf { viaop[__h1](Gp { a: &mut h.t.p, b: peek(h.w) }) };
    let __t1 = fU[Alloc](&mut h);
    destroy x;
    __t1
}
struct Buf__std__buf as Buf<T: linear>: destruct unsafe portable {
    data: Ptr[home] T,
    len: usize,}
pub fn Buf__std__buf__push<T: drops {Alloc}
, r: region>[Alloc: Alloc](__self: &mut Buf__std__buf<T>, x: T) -> Unit {
    unsafe {
        ptr_write(ptr_offset(__self.data, __self.len), x);}
}
