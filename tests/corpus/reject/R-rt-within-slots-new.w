// corpus.md §5.E R-rt-within-slots-new ❌ R-Residual: a `within` block in a handler's `finally` grows its own `Slots` table's slot array
// `slot_new` opens a slot, growing the array by a chunk through the table's backing, the root `Alloc` (R-FrameAlloc clause 1), which the handler's code does not see: it charges `Alloc` (R-Owner clause 7), which `names only {}` excludes (decision 6300). The first eight `slot_new`s fill the first chunk; the ninth, inside the block, takes a second.
//~ ERROR R-Residual @11
//~ UNCHECKED violation effect-row
effect Nop { tail op nop() -> Unit; }
handler Grow(s: Slots[Unit, once]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        let i = 0;
        loop { if i == 8 { break } else { let k = slot_new(self.s); i = i +% 1 } };
        within names only {} edges {} { let k = slot_new(self.s); () };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with t = Grow(slots[al]()) { t.nop() };
    0
}
//| effect Nop {
//|     fn nop();
//| }
//| handler Grow(s: Slots<Unit, once>): shared strict cross for Nop {
//|     fn nop() {}
//|     finally {
//|         for i in 0..8 { let _ = slot_new(self.s); }
//|         within names only {} edges {} { let _ = slot_new(self.s); };
//|         slot_drop(self.s)
//|     }
//| }
//| fn main() -> Int with Alloc {
//|     with Grow(slots()) { nop() };
//|     0
//| }
