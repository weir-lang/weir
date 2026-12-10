// corpus.md §5.N R-exit-region-option-list-shape ❌ R-ShapeStable
// Nearest reject to `A-exit-region-option-list`: borrowing into `n.next`'s `Some(next_ref)` payload through `n: Ref[r] Node` (a non-unique path) is rejected by R-ShapeStable, because another alias to `n` can overwrite `n.next = None` while `next_ref` is live (shape monitor).
//~ ERROR R-ShapeStable @9
//~ UNCHECKED violation shape
struct Node: forget { val: Int, next: Option<Ref[home] Node> }

fn step_bad<r: region>(n: Ref[r] Node) -> Int {
    match &n.next {
        Some(next_ref) => {
            n.next = None<Ref[r] Node>;
            (*next_ref).val
        },
        None => 0,
    }
}

fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let n2 = alloc_ref(r, Node { val: 20, next: None<Ref[r] Node> });
    let n1 = alloc_ref(r, Node { val: 10, next: Some<Ref[r] Node>(n2) });
    step_bad(n1)
}
//| match &n.next {
//|     Some(next_ref) => { n.next = None; (*next_ref).val } // ERROR R-ShapeStable: payload borrow through `Ref[r]`
//|     None => 0,
//| }
