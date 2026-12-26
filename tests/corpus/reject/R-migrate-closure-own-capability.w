// corpus.md §5.K.207 R-migrate-closure-own-capability ❌ R-Migrate: a closure is called by its name and given `io`, by which it suspends, while `p`, which stays on its thread, is held
// What a closure does by its own capability parameter is its call's by what that gives it (R-Call clause 3). Found by an adversary of the self-hosted checker.
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
struct SP: forget affine { n: Int }
fn main() -> Int {
    let acc = 0;
    with io = WorkStealing { let p = SP { n: 3 }; let fc = fn[j: Io] || -> Unit { j.readable() }; fc[io](); acc = p.n; };
    acc
}
