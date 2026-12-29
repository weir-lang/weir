// corpus.md §5.K.208 R-envelope-callback-that-aborts-past-a-guard ❌ R-Envelope: `d` and `h` take a callback whose envelope has no abort edge, and are handed one that throws: the box a guard destroys is destroyed again
// Found by breaking the self-hosted check: with a mutant of `leads` (origin.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Envelope @12
//~ ERROR R-Envelope @13
//~ UNCHECKED violation object-liveness
struct P: forget copy { a: Int, b: Int }
effect E0 { tail op o(x: Int) -> Int; }
handler C for Throw { raise throw(m: Str) { 0 } }
handler H0(mut g0: &Int) for E0 { tail o(x: Int) { x } finally { let y = *self.g0; if y < 5 { event("few") } else { event("no") } } }
fn d[al: Alloc](x: Box[_] P, f: fn(Int) -> Int) -> Int { { with c = H0(&(*x).b) { f(1) on_abort { destroy x }; () } } on_abort { () }; destroy x; 1 }
fn h[al: Alloc](x: Box[_] P, f: fn(Int) -> Int) -> Int { with c = H0(&(*x).b) { f(1) on_abort { destroy x }; () }; destroy x; 1 }
fn m1[al: Alloc]() -> Int { let p = new[al] P { a: 1, b: 2 }; with t = C { d[al](p, |i: Int| -> Int { t.throw("e") }) } }
fn m2[al: Alloc]() -> Int { let p = new[al] P { a: 1, b: 2 }; with t = C { h[al](p, |i: Int| -> Int { t.throw("e") }) } }
fn main[al: Alloc]() -> Int { m1[al]() +% m2[al]() }
