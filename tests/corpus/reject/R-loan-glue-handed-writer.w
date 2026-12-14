// corpus.md §5.S.2 R-loan-glue-handed-writer ❌ W-Type, R-Spawn: R-loan-state-handed-writer in drop glue: `SG`'s field `h: &Rc[heap] S2` handed to a writer while `&*(*self.h).r` is live (hole 7374)
// W-Type rejects the callee's write through the `&mut` reached past the handle (W-Type clause 15), the one report: R-Loan's at the handing, which ended `s`'s loan, went with that route (decision 7770). Unchecked, frozen-referent fires at the read.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn fw(y: &Rc[heap] S2) -> Unit { *(*y).r = 5 }
struct SG: destruct { h: &Rc[heap] S2 } drop {
    let s = &*(*self.h).r;
    fw(self.h);
    let z = *s;
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let sg = SG { h: &b };
    destroy sg;
    destroy b;
    n
}
