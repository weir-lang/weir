// corpus.md §5.N A-exit-region-option-list ✅ Singly linked list in a region with `Option<Ref[r] Node>` links
// `Node` is a homed struct whose `next` field is `Option<Ref[home] Node>` (prelude `Option<T>` instantiated at `Ref[home] Node`). `sum_list<r: region>` traverses the list in region `r`, and `scale_head<r: region>` mutates `n.val` in place while `set_next<r: region>` replaces `n.next` whole (R-ShapeStable, R-Home).
//~ OUTCOME value 120
//~ TRACE visit, visit, visit
struct Node: forget { val: Int, next: Option<Ref[home] Node> }

fn step_ref<r: region>(n: Ref[r] Node) -> Option<Ref[r] Node> {
    match &n.next {
        Some(_) => None<Ref[r] Node>,
        None => None<Ref[r] Node>,
    }
}

pub fn sum_node<r: region>(n: Ref[r] Node, next1: Option<Ref[r] Node>, next2: Option<Ref[r] Node>) -> Int {
    event("visit");
    let v1 = match next1 {
        Some(m) => { event("visit"); m.val },
        None => 0,
    };
    let v2 = match next2 {
        Some(m) => { event("visit"); m.val },
        None => 0,
    };
    n.val +% v1 +% v2
}

pub fn scale_head<r: region>(n: Ref[r] Node, factor: Int) -> Unit {
    n.val = n.val *% factor
}

pub fn set_next<r: region>(n: Ref[r] Node, next: Option<Ref[r] Node>) -> Unit {
    n.next = next
}

fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let n3 = alloc_ref(r, Node { val: 30, next: None<Ref[r] Node> });
    let n2 = alloc_ref(r, Node { val: 20, next: Some<Ref[r] Node>(n3) });
    let n1 = alloc_ref(r, Node { val: 10, next: None<Ref[r] Node> });
    set_next(n1, Some<Ref[r] Node>(n2));
    scale_head(n1, 7);
    let _ = step_ref(n1);
    sum_node(n1, Some<Ref[r] Node>(n2), Some<Ref[r] Node>(n3))
}
//| struct Node { val: Int, next: Option<Ref<home, Node>> }
//| pub fn sum_list<r>(head: Option<Ref<r, Node>>) -> Int
