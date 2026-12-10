// corpus.md §5.R.9 R-group-op-outside-cross ❌ R-Device, W-Type: `slot_group` and `slot_group_close` in a handler with one `Slots` field that is not `cross`

// R-Device clause 15: the group built-ins are written in a `cross` handler with one `Slots` field (`check_slot_op`). Unchecked, the program returns 0.
//~ ERROR R-Device @11
//~ ERROR W-Type @11
//~ UNCHECKED outcome
effect X {
    tail op ping() -> Unit;
}
handler E(s: Slots[Unit, once]) for X shared {
    tail ping() { let g = slot_group(self.s); slot_group_close(self.s, g) }
    finally { slot_drop(self.s) }
}
fn main[al: Alloc]() -> Int {
    with x = E(slots[al]()) { x.ping(); () };
    0
}
