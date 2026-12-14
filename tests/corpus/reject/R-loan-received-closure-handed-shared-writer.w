// corpus.md §5.S.2 R-loan-received-closure-handed-shared-writer ❌ W-Type, R-Spawn: A-loan-received-closure-handed-shared-reader with `rdx` writing through the `&mut` the payload holds; `f` reads through `x` after the closure ran (decision 7340)
// W-Type rejects `rdx`'s write through the payload's `&mut` (W-Type clause 15), the one report: R-Loan's where the closure was handed on, which ended the entry loan `&*x` (`Lands::Callee`, decision 7330), went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @10
//~ ERROR R-Spawn @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn rdx(h: &Rc[heap] S2) -> Int { *(**h).r = 5; 0 }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int { run0(|| -> Unit { let t = rdx(x); }); *(**x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }
