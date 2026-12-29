// corpus.md §5.K.208 W-explicit-drop-beside-a-field-lent-to-a-generic ❌ W-ExplicitDrop: `pu` never destroys what it was given; the loan of a field of `list` that its caller hands it is no fault
// Found by breaking the self-hosted check: with a mutant of `stored` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED outcome
struct L: destruct { v: Int,}
struct One: destruct { f0: &mut L }
struct B<T>: forget { x: Option<T> }
fn pu<T>(b: &mut B<T>, x: T) -> Unit {}
fn go(list: One) -> Unit { let r = B<&mut Int> { x: None<&mut Int> }; pu<&mut Int>(&mut r, &mut list.f0.v);}
fn main() -> Int { 0}
