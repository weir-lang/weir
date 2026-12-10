// corpus.md §5.J A-bound-generic-destroy-bounded-caller ✅ R-BoundSupply: a generic `g<T>` within `soft` hands its `T` to the limited `rt<T>`, which destroys it; `main` calls `g<D>`, `D`'s glue calling an extern declaring `{ block }` (decision 6841)
// `T`'s glue is out of view in `g`, so the call `rt<T>` is admitted because `g` is itself within `soft` (R-BoundSupply clause 4), and `main`'s call `g<D>` holds `D`'s glue, `{block}`, to `g`'s limit (clause 2).
//~ OUTCOME value 1
extern "C" fn grab(a: Int) -> Int with { block } { a }
struct D: destruct { n: Int } drop { grab(self.n); () }
limit soft = names only {Free} ground {heap, block};
fn rt<U>(s: U) -> Int within soft { destroy s; 1 }
fn g<T>(x: T) -> Int within soft { rt<T>(x) }
fn main() -> Int { g<D>(D { n: 1 }) }
