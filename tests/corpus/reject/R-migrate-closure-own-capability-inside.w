// corpus.md §5.K.207 R-migrate-closure-own-capability-inside ❌ R-Migrate: a closure holds `p`, which stays on its thread, while it suspends by its own capability parameter, which its call gives it
// As R-migrate-closure-own-capability, held in the closure's own frame.
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
struct SP: forget affine { n: Int }
fn main() -> Int {
    let acc = 0;
    with io = WorkStealing { let fc = fn[j: Io] || -> Unit { let p = SP { n: 3 }; j.readable(); let q = p.n; () }; fc[io](); };
    acc
}
