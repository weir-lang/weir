// corpus.md §5.K.207 R-with-one-argument-too-many ❌ W-Arity: a `with` gives its handler one argument more than it has fields
// What the instance's state writes was read off a field for each argument, and the last has none.
//~ ERROR W-Arity @6
effect E { fallible op go() -> Int; }
handler H(a: Int) for E { fallible go() { abort(self.a) } }
fn main() -> Int { let v = 1; with e = H(v, v) { e.go() } }
