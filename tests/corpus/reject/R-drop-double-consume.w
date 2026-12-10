// corpus.md §5.K.5 R-drop-double-consume ❌ W-Move

// The same (as R-finally-double-consume) in drop glue. Drop glue moves `self.q` out twice.
//~ ERROR W-Move @6
//~ UNCHECKED violation object-liveness
struct Holder: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q); drop_empty(self.q) }
fn main[alloc: Alloc, fr: Free]() -> Unit { let h = new[alloc] Holder { q: queue() }; destroy h }
//| struct Holder: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q); drop_empty(self.q) }
