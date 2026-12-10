// corpus.md §5.D A-unbox-option-match ✅ A box taken out of an `Option<Box[_] Node>` by `match` is unboxed: a linked list popped node by node, each payload kept and its block freed (value 6)

// `pop` moves the head box out of the list, unboxes it, and hands back its value and the rest of the list: no clone of the node, no placeholder (docs/research/unbox.md).
//~ OUTCOME value 6
struct Node: destruct { v: Int, next: Option<Box[home] Node> }
fn sum[fr: Free](l: Option<Box[_] Node>) -> Int {
    let acc = 0;
    let cur = l;
    loop {
        match cur {
            Some(b) => {
                let n = unbox[fr](b);
                match n { Node(v, next) => { acc = acc +% v; cur = next; } }
            },
            None => { break; },
        }
    };
    acc
}
fn main[al: Alloc, fr: Free]() -> Int {
    let n3 = new[al] Node { v: 3, next: None<Box[_] Node>() };
    let n2 = new[al] Node { v: 2, next: Some<Box[_] Node>(n3) };
    let n1 = new[al] Node { v: 1, next: Some<Box[_] Node>(n2) };
    sum[fr](Some<Box[_] Node>(n1))
}
//| fn sum(l: Option<Box<Node>>) -> Int { let mut acc = 0; let mut cur = l; while let Some(b) = cur { let n = Box::into_inner(b); acc += n.v; cur = n.next; } acc }
