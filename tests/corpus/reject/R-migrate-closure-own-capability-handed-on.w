// corpus.md §5.K.207 R-migrate-closure-own-capability-handed-on ❌ R-Migrate: a closure handed to a function holds `p` while it suspends by its own capability parameter, which that function gives it
// Who has the closure gives it any capability its bound admits.
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
struct SP: forget affine { n: Int }
fn call[io: Io](f: fn[i: Io]() -> Unit) -> Unit { f[io]() }
fn main() -> Int {
    with io = WorkStealing { call[io](fn[j: Io] || -> Unit { let p = SP { n: 3 }; j.readable(); let q = p.n; () }) };
    1
}
