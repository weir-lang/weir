// corpus.md §5.S.2 R-loan-state-closure-handed-callee-writer ❌ W-Type, R-Spawn: a tail clause copies its state field `h: &Rc[heap] S2` and hands `run0` a closure handing the copy to `w1`, which writes through the payload's `&mut`; the clause reads through `self.h` after (hole 7379)
// W-Type rejects `w1`'s write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. The loan the write freezes is the clause's entry loan `&*self`, on `*self`, which has no type of its own, so the holders `region_write` picked by type for the callee's region write never met it; finding 7379 had the call in the closure record the stand-in it lands on (`Lands::Callee(true)`, `note_landed`), so R-Loan reported handing the closure on, until decision 7770 deleted that route. Unchecked, frozen-referent reports the read. Finding 7379's witness (spikes/r7100-loan/closure-record/probes/f7379-fld-handed-callee.w).
//~ ERROR W-Type @7
//~ ERROR R-Spawn @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn w1(y: &Rc[heap] S2) -> Unit { *(*y).r = 5 }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke { tail poke() { let hh = self.h; run0(|| -> Unit { w1(hh); }); *(*self.h).r } }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = with c0 = HP(&b) { c0.poke() }; destroy b; v }
