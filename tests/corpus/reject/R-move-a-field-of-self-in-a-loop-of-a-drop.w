// corpus.md §5.K.208 R-move-a-field-of-self-in-a-loop-of-a-drop ❌ W-Move: the `drop` block takes `self.inner` in a loop, whose second turn finds it gone
// Found by breaking the self-hosted check: with a mutant of `again` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Move @6
//~ UNCHECKED outcome
struct Inner: forget {}
struct Outer: destruct { inner: Inner } drop { for i in 0..2 { let x = self.inner; }; }
fn main() -> Unit {}
