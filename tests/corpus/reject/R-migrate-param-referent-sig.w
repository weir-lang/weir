// corpus.md §5.D.1 R-migrate-param-referent-sig ❌ R-Migrate
// Declaring `-> &{r} Int` on `wait[io: Io](r: &Int) -> &{r} Int` does not make `r`'s referent portable: `wait` still holds `r` across `io.readable()`, and calling `wait[io](&a.v)` on an affine `A` under `WorkStealing` is rejected (R-Migrate; migration monitor).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn wait[io: Io](r: &Int) -> &{r} Int { io.readable(); r }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        let r = wait[io](&a.v); *r
    }
}
