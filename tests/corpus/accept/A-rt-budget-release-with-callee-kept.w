// corpus.md §5.E A-rt-budget-release-with-callee-kept ✅ R-Residual: R-rt-budget-release-with-callee's neighbour: the clause leaves the value in the state (decision 7347)
// No clause destroys the `D` whose glue calls the extern, so `f`'s residual runs no glue and `g` stays within `realtime`; `main` destroys it after `g` returns.
//~ OUTCOME value ()
extern "C" fn poke(a: Int) -> Int { a }
struct D: destruct { n: Int } drop { poke(self.n); () }
effect Drop1 { tail op go() -> Unit; }
handler K(mut d: &mut Option<D>) for Drop1 {
    tail go() { () }
}
fn f(o: &mut Option<D>) -> Unit { with k = K(o) { k.go() } }
fn g(o: &mut Option<D>) -> Unit within realtime { f(o) }
fn main() -> Unit {
    let o = Some<D>(D { n: 1 });
    g(&mut o);
    match o { Some(d) => { destroy d }, None => {} }
}
