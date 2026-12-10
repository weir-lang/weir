// corpus.md §5.V R-binder-cap-like-variant ❌ W-Name A capability parameter spelled like a variant: the placed field `(Nil)` read the variant in the checker and the capability at run time (decision 271; ill-formed run)
//~ ERROR W-Name @6
//~ UNCHECKED ill-formed
enum Link: forget copy { Next(Ref[home] Node[home]), Nil }
struct Node: forget copy { val: Int, next: Link[home] }
fn main[Nil: Alloc]() -> Int {
    let a = arena[Nil]();
    let n = alloc_ref(a, Node { val: 30, next: (Nil) });
    n.val
}
