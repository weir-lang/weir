// corpus.md §5.J R-bound-generic-destroy-glue ❌ R-BoundSupply: a generic `rt<U>` within `names only {Free} ground {heap, block}` destroys its `U`, and `main` calls `rt<D>`, `D`'s glue calling a row-less extern (decision 6841)
// The glue of the type argument runs inside `rt`, though what it reaches with no capability is charged at the instantiating call (R-NoAmbient clause 3): the type argument carries its glue into the limited callee, whose ambient atoms `{foreign}` the limit excludes (R-BoundSupply clause 2). Unchecked, `effect-row` fires inside `rt` at the glue's extern call.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct D: destruct { n: Int } drop { poke(self.n); () }
limit soft = names only {Free} ground {heap, block};
fn rt<U>(s: U) -> Int within soft { destroy s; 1 }
fn main() -> Int { rt<D>(D { n: 1 }) }
