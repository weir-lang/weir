// corpus.md §5.K.207 R-init-out-parameter-set-in-a-loop ❌ R-Init: a loop that may turn again sets the whole of an `&out` parameter, over what the turn before it left there
// Found by selfhost/fuzz (7227277): the self-hosted check asked of the borrow, not of what it points to, whether it is owed.
//~ ERROR R-Init @6
//~ UNCHECKED outcome
struct D: destruct { x: Int } drop { event("d") }
fn put(p: &out D) -> Unit { loop {
    *p = D { x: 2 };
    if twice() { break } else { () }
} }
effect Two { tail op two() -> Bool; }
fn twice() -> Bool { true }
fn main() -> Unit { let d: D = uninit; put(&mut d); destroy d }
