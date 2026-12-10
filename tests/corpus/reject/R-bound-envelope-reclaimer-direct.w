// corpus.md §5.J R-bound-envelope-reclaimer-direct ❌ R-BoundSupply: R-bound-envelope-reclaimer-caprow with `run` calling the callback itself, no limited code around the call
// The same entry and the same test (R-BoundSupply clauses 1, 2, 7; decision 6991): the envelope limits the closure wherever `run` calls it. Unchecked, `effect-row` fires where `D`'s glue reaches `LgF`'s clause calling `poke` inside the callback's extent (decision 7110).
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
limit soft = names only {Free, Lg} ground {heap, block};
fn run(f: fn() -> Unit within soft) -> Unit { f() }
fn main() -> Int { with l = LgF { let o = Some<D>(D { n: 1 }); run(|| -> Unit { match replace(&mut o, None<D>()) { Some(x) => destroy x, None => () } }); destroy o; 1 } }
