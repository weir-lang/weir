// corpus.md §5.S.2 R-loan-received-closure-handed-callee-callee-writer ❌ W-Type: R-loan-received-closure-handed-shared-writer with `rdx` handing the payload's `&mut` to `mzs1`, which writes through it; `f` reads through `x` after the closure ran (hole 7377)
// W-Type rejects `rdx`'s copy of the payload's `&mut` past the handle it received (W-Type clause 15), the one report. Hole 7377's fix had `rdx`'s summary say it writes region `heap` (`note_landed`), the call in the closure record it (`Lands::Callee`) and handing the closure on end `&*x`, R-Loan; that route went with decision 7770. Before, only a write spelled through the handle published its region. Unchecked, frozen-referent reports the read. `just mutate-set` mutant 78277 (store-to-helper), seed 2.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn mzs1(h: &mut Int) -> Unit { *h = 5 }
fn rdx(h: &Rc[heap] S2) -> Unit { mzs1((**h).r) }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int { run0(|| -> Unit { rdx(x) }); *(**x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }
