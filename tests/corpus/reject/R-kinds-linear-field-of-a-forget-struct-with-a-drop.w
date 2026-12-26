// corpus.md §5.K.208 R-kinds-linear-field-of-a-forget-struct-with-a-drop ❌ R-Kinds: a `drop` that empties the queue does not help: a `forget` struct may be dropped by nothing, and its field is `linear`
// Found by breaking the self-hosted check: with a mutant of `structure` (items.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Kinds @5
//~ UNCHECKED outcome
struct Holder: forget { q: Queue[Unit, once] } drop { drop_empty(self.q) }
fn main[alloc: Alloc]() -> Unit {
    let h = new[alloc] Holder { q: queue() };
    destroy h
}
