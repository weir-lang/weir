// corpus.md §5.J R-pause-closure-token-across-a-closure-it-hands-on ❌ R-Migrate: a closure hands on one that pauses through the capability it was given, a `strict` handler that is exclusive, and performs on it after
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler MvX(mut n: Int) for Y strict { tail read() { self.n } linear rest() cont k { migrate(); self.n = 1; resume k(()) } }
fn p0(f: fn() -> Int) -> Int { f() }
fn py(f: fn[y: Y]() -> Int) -> Int { with y = MvX(0) { f[y]() } }
fn main() -> Int { py(fn[y: Y] || -> Int { p0(|| -> Int { y.rest(); 1 }) +% y.read() }) }
