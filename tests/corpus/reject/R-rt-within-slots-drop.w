// corpus.md §5.E R-rt-within-slots-drop ❌ R-Residual: a `within` block in a handler's `finally` drops its own `Slots` table
// `slot_drop` gives the slot array's chunks and the table's state back through the table's backing (R-FrameAlloc clause 1), which the handler's code does not see: it charges `Free` (R-Owner clause 7), which `names only {}` excludes (decision 6300).
//~ ERROR R-Residual @10
//~ UNCHECKED violation effect-row
effect Nop { tail op nop() -> Unit; }
handler Two(s: Slots[Unit, once]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        let k = slot_new(self.s);
        within names only {} edges {} { slot_drop(self.s) }
    }
}
fn main[al: Alloc]() -> Int {
    with t = Two(slots[al]()) { t.nop() };
    0
}
//| effect Nop {
//|     fn nop();
//| }
//| handler Two(s: Slots<Unit, once>): shared strict cross for Nop {
//|     fn nop() {}
//|     finally {
//|         let _ = slot_new(self.s);
//|         within names only {} edges {} { slot_drop(self.s) }
//|     }
//| }
//| fn main() -> Int with Alloc {
//|     with Two(slots()) { nop() };
//|     0
//| }
