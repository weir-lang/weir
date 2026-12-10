// corpus.md §5.O.6 R-bound-state-reclaim-caprow ❌ R-BoundSupply: a clause destroys a `D` from its handler's state with the `Lg` capability the handler captured, and a function within `soft` performs its op: `D`'s glue runs `LgF`'s clause, which calls a row-less extern (decision 6844)
// `Rcl`'s clause runs `D`'s drop glue with `l`, a capability of its instance, so `Rcl`'s clause row is closed over `LgF`'s, `{foreign}` with `Lg` (R-BoundSupply clause 3), and `go`'s limit holds it where `main` supplies `h`. Unchecked, the effect-row monitor fires inside `go`.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
extern "C" fn poke(a: Int) -> Int { a }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
limit soft = names only {Rc2} ground {heap, block};
effect Rc2 { tail op rc() -> Unit; }
handler Rcl[l: Lg](mut d: Option<D>) for Rc2 { tail rc() { match replace(&mut self.d, None<D>()) { Some(x) => { destroy[l] x }, None => {} } } finally { match self.d { Some(x) => { destroy[l] x }, None => {} } } }
fn go[h: Rc2]() -> Int within soft { h.rc(); 1 }
fn main() -> Int { with l = LgF { with h = Rcl[l](Some<D>(D { n: 1 })) { go[h]() } } }
