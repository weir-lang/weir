// corpus.md §5.K.208 A-kinds-clauses-of-a-handler-that-owns-a-queue ✅ R-Kinds: a handler with a `once` clause, a `linear` one and a queue of continuations is installed only past an argument that throws (unwind "m19")
// Found by breaking the self-hosted check: with a mutant of `Does::edges` (handled.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME unwind "m19"
effect E0 { once op o00(p0: &mut Int, p1: &mut Int, p2: Box[_] N) -> Unit; once op o01() -> Unit;}
enum N: forget { V1(Int),}
struct R: linear { f0: N }
fn g0<U0: copy drops {}
, U1: linear drops {}
>(a0: U0, a1: &U0, a2: U1) -> U1 { a2 }
handler H0[al: Alloc](mut q: Queue[Unit, once]) for E0 {
    once o00(p0: &mut Int, p1: &mut Int, p2: Box[_] N) cont k { destroy p2; let y5 = resume k( ());}
    linear o01() cont k { resume k( ()) }
    finally { let k8 = pop(self.q); cancel k8; drop_empty(self.q);}
}
fn main[rt0: Throw, rt2: Fatal, rt4: Alloc]() -> Int {
    let x13 = 9;
    let x23 = g0<Int, R>(x13 +% 2 +% 7, rt0.throw("m19"), R { f0: V1( 0) });
 let x29 = with w25 = H0[rt4](queue()) { rt2.fatal("m27") };}
