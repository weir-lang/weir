// corpus.md §5.J R-pause-closure-token-across-another-pause ❌ R-Migrate: a closure pauses through a `strict` handler it captured, then performs on the capability it is given, whose handler is exclusive and stays on its thread
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler Move for Y shared strict { tail read() { 1 } linear rest() cont k { migrate(); resume k(()) } }
effect R { tail op get() -> Int; }
handler Ex(mut n: Int) for R { tail get() { self.n = self.n +% 1; self.n } }
fn run(f: fn[y: R]() -> Int) -> Int { with y = Ex(0) { f[y]() } }
fn main() -> Int {
    with out = Move { run(fn[y: R] || -> Int { out.rest(); y.get() }) }
}
