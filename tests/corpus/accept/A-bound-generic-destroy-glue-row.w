// corpus.md §5.J A-bound-generic-destroy-glue-row ✅ R-BoundSupply: R-bound-generic-destroy-glue's neighbour: `D`'s glue calls an extern declaring the row `{ block }`, which `rt`'s limit admits (decision 6841)
// The type argument carries its glue's ambient atoms into the limited callee (R-BoundSupply clause 2), here `{block}`, within `names only {Free} ground {heap, block}`.
//~ OUTCOME value 1
extern "C" fn grab(a: Int) -> Int with { block } { a }
struct D: destruct { n: Int } drop { grab(self.n); () }
limit soft = names only {Free} ground {heap, block};
fn rt<U>(s: U) -> Int within soft { destroy s; 1 }
fn main() -> Int { rt<D>(D { n: 1 }) }
