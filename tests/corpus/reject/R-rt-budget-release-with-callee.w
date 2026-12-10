// corpus.md §5.E R-rt-budget-release-with-callee ❌ R-Residual: `realtime` code calls a helper that installs a handler whose clause destroys a value from its state, whose drop glue calls a row-less extern (decision 7347)
// The clause takes `D` out of `K`'s state and destroys it: its glue's ambient `foreign` is what the clause runs beyond its row, which `f`'s residual holds because `f` installs `K` (R-Residual clause 1, R-NoAmbient clause 3), so `g`'s call of `f` brings it into `g`'s residual (R-Residual). Unchecked, `effect-row` fires where the glue's extern call runs inside `g`.
//~ ERROR R-Residual @12
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct D: destruct { n: Int } drop { poke(self.n); () }
effect Drop1 { tail op go() -> Unit; }
handler K(mut d: &mut Option<D>) for Drop1 {
    tail go() { match replace(self.d, None<D>()) { Some(x) => { destroy x }, None => {} } }
}
fn f(o: &mut Option<D>) -> Unit { with k = K(o) { k.go() } }
fn g(o: &mut Option<D>) -> Unit within realtime { f(o) }
fn main() -> Unit {
    let o = Some<D>(D { n: 1 });
    g(&mut o);
    match o { Some(d) => { destroy d }, None => {} }
}
