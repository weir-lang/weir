// corpus.md §5.K.50 R-glue-generic-answer-loud ❌ R-Bound: inside a generic struct's drop glue, a `with` body of its type parameter `T` is not quiet, since `T`'s glue may use the capabilities the glue takes
// (kills `src/check/drops.rs:257:13: delete field caps from struct UnitScope expression in Checker<'p>::glue_scope`) A struct's type parameters are bounded `drops` by its glue's capabilities (`glue_scope`), so destroying a `T` there performs `Lg` and frees through `al`; `Done` destroys the body's value, which needs a quiet answer (R-answer-destroy-loud). Static only.
//~ ERROR R-Bound @8
effect Lg { tail op log(m: Str) -> Unit; }
effect P { once op a() -> Unit; }
handler Done[al: Alloc] for P { once a() cont k { let r = resume k(()); destroy r; loop {} } }
struct W<T>: destruct { v: T } drop[lg: Lg, al: Alloc] {
    let w = with h = Done[al] { h.a(); self.v };
    destroy[lg, al] w
}
fn main() -> Unit { () }
