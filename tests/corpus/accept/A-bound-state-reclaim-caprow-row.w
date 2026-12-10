// corpus.md §5.O.6 A-bound-state-reclaim-caprow-row ✅ R-BoundSupply: R-bound-state-reclaim-caprow's neighbour: `LgF`'s clause runs nothing and `soft` names `Lg`, so the clause row of `Rcl`, closed over the capability its clause destroys the state's `D` with, is within it (decision 6844)
// The clause performs `Lg` through `D`'s glue, and `LgF`'s clause row is `{}`: all within `soft`. Value 1.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
limit soft = names only {Rc2, Lg} ground {heap, block};
effect Rc2 { tail op rc() -> Unit; }
handler Rcl[l: Lg](mut d: Option<D>) for Rc2 { tail rc() { match replace(&mut self.d, None<D>()) { Some(x) => { destroy[l] x }, None => {} } } finally { match self.d { Some(x) => { destroy[l] x }, None => {} } } }
fn go[h: Rc2]() -> Int within soft { h.rc(); 1 }
fn main() -> Int { with l = LgF { with h = Rcl[l](Some<D>(D { n: 1 })) { go[h]() } } }
