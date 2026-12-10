// corpus.md §5.S.2 R-loan-received-closure-handed-callee-copy-writer ❌ W-Type: R-loan-received-closure-handed-shared-writer with `wq` writing through a copy of the payload's `&mut`, two calls below the closure; `f` reads through `x` after the closure ran (hole 7377)
// W-Type rejects `wq`'s copy of the payload's `&mut` past the handle (W-Type clause 15), the one report. Hole 7377's fix had `wq`'s and `hop`'s summaries say they write region `heap` (`note_landed`, `Lands::Callee`, `write_puts`) and handing the closure on end `&*x`, R-Loan; that route went with decision 7770. Before, `wq`'s summary wrote nothing, as no place of its write crosses the handle. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @6
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wq(h: &Rc[heap] S2) -> Unit { let q = (**h).r; *q = 5 }
fn hop(h: &Rc[heap] S2) -> Unit { wq(h) }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int { run0(|| -> Unit { hop(x) }); *(**x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }
