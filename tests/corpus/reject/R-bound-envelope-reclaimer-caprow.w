// corpus.md §5.J R-bound-envelope-reclaimer-caprow ❌ R-BoundSupply: a closure destroying the `D` of an in-view `Option<D>`, whose glue performs `Lg` through a handler whose clause calls a row-less extern, is supplied for a callback typed `within soft`, which `run` passes on to `soft` code
// The closure supplied for a `within soft` callback is an extent within `soft`, entered where it is handed (R-BoundSupply clause 1, R-Envelope clause 12): the glue it runs uses `l`, whose closed clause row `{foreign}` is held there as at a limited callee's call (R-BoundSupply clauses 2, 7; decision 6991). `run` may pass `f` to `inner`, within `soft`, since its envelope is within it (R-Residual clause 3). Unchecked, `effect-row` fires in the callback at the clause's extern call.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
limit soft = names only {Free, Lg} ground {heap, block};
fn inner(f: fn() -> Unit within soft) -> Unit within soft { f() }
fn run(f: fn() -> Unit within soft) -> Unit { inner(f) }
fn main() -> Int { with l = LgF { let o = Some<D>(D { n: 1 }); run(|| -> Unit { match replace(&mut o, None<D>()) { Some(x) => destroy x, None => () } }); destroy o; 1 } }
