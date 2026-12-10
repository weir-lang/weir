// corpus.md §5.S.2 R-loan-received-child-callee-callee-writer ❌ W-Type: a closure `f` calls runs `rdx`, which hands the payload's `&mut` to `mzs1`, a writer; `f` reads through `x` after the call (hole 7377)
// W-Type rejects `rdx`'s copy of the payload's `&mut` past the handle (W-Type clause 15), the one report. Hole 7377's fix had the child's closure record what `rdx`'s summary wrote (`note_landed`; `Lands::Callee`), so its start ended the entry loan `&*x`, R-Loan; that route went with decision 7770. Before, `rdx`'s summary wrote nothing and the child recorded nothing. Unchecked, frozen-referent reports the read. Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn mzs1(h: &mut Int) -> Unit { *h = 5 }
fn rdx(h: &Rc[heap] S2) -> Unit { mzs1((**h).r) }
fn f(x: &Rc[heap] S2) -> Int { let k = || -> Unit { rdx(x) }; k(); *(**x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }
