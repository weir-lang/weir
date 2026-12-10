// corpus.md §5.K.46 R-dyn-closure-capture-param-migrates ❌ R-Migrate: a plain closure holds a captured parameter's referent across a migrating suspension, so its function holds the argument
// (kills `src/check/calls.rs:1148:20: delete ! in Checker<'p>::check_closure`) only a `dyn` literal's captures are its own portable copies; an ordinary closure's captured parameter referent stays the caller's to check.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn g[io: Io](r: &Int) -> Int {
    let f = || -> Int { io.readable(); *r };
    f()
}
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        g[io](&a.v)
    }
}
