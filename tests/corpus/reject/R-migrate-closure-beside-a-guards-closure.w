// corpus.md §5.K.17 R-migrate-closure-beside-a-guards-closure ❌ R-Migrate: a closure bound where an `on_abort` guards the literal, whose guard writes a closure too: the call runs the literal, and not the guard's; found by the mutate fuzz (decision 16992)
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
struct SP: forget affine { n: Int }
fn main() -> Int {
    with io = WorkStealing {
        let fc = fn[j: Io] || -> Unit {
            let p = SP { n: 3 };
            j.readable();
            let _q = p.n;
            ()
        } on_abort {
            let _gc = || -> Unit { () };
        };
        fc[io]();
    };
    0
}
