// corpus.md §5.K.196 A-mut-gate-array-lit-fresh-owner ✅ R-ContCapture: A-handler-struct-fresh with the handler's field an `Array[1] S`: an array literal whose elements start empty starts empty (value 0)
// (kills `src/check/expr.rs:1370:13: delete field owner from struct ExprInfo expression in Checker<'p>::check_array_lit`, as of b3dd1345, under which the array was a foreign owner: R-ContCapture)
//~ OUTCOME value 0
effect Park { once op park() -> Unit; }
struct S: destruct { q: Queue[Unit, once], n: Int } drop { drop_empty(self.q) }
handler Sched(mut s: Array[1] S) for Park {
    once park() cont k { resume k(()) }
    finally { let s = self.s; destroy s }
}
fn main() -> Int {
    with p = Sched([S { q: queue(), n: 1 }]) { p.park() };
    0
}
