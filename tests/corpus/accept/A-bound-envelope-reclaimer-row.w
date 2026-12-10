// corpus.md §5.J A-bound-envelope-reclaimer-row ✅ R-BoundSupply: R-bound-envelope-reclaimer-caprow's neighbour: the glue's handler runs nothing, so the closure under `within soft` carries a clause row `{}` its envelope admits (decision 6991)
// The closure is charged `Lg` by name, within `soft`, and the capability its glue runs is held by its closed clause row, here empty (R-BoundSupply clause 7).
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
limit soft = names only {Free, Lg} ground {heap, block};
fn inner(f: fn() -> Unit within soft) -> Unit within soft { f() }
fn run(f: fn() -> Unit within soft) -> Unit { inner(f) }
fn main() -> Int { with l = LgF { let o = Some<D>(D { n: 1 }); run(|| -> Unit { match replace(&mut o, None<D>()) { Some(x) => destroy x, None => () } }); destroy o; 1 } }
