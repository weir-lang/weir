// corpus.md §5.D.1 A-pool-lru-list ✅ R-GenCheck, R-Home
// An LRU doubly-linked list in a `pool[al]()` region with `next`/`prev: Option<Gen[home] Node>`, removal, slot reuse by `gen_new`, and re-insertion at the head; every explored path is clean.
//~ EVERY value 432
//~ TRACE evict_1, head_4
struct Node: forget copy {
    key: Int,
    prev: Option<Gen[home] Node>,
    next: Option<Gen[home] Node>,
}
fn unlink<r: region>[pa: Panic](
    g: Gen[r] Node,
    head: &mut Option<Gen[r] Node>,
    tail: &mut Option<Gen[r] Node>,
) -> Node[r] {
    let cur = gen_get[pa](g);
    match cur.prev {
        Some(pr) => {
            let pv = gen_get[pa](pr);
            let _ = gen_set[pa](pr, Node { key: pv.key, prev: pv.prev, next: cur.next });
            ()
        },
        None => *head = cur.next,
    };
    match cur.next {
        Some(nx) => {
            let nv = gen_get[pa](nx);
            let _ = gen_set[pa](nx, Node { key: nv.key, prev: cur.prev, next: nv.next });
            ()
        },
        None => *tail = cur.prev,
    };
    Node { key: cur.key, prev: None<Gen[r] Node>, next: None<Gen[r] Node> }
}
fn push_front<r: region>[pa: Panic](
    g: Gen[r] Node,
    key: Int,
    head: &mut Option<Gen[r] Node>,
    tail: &mut Option<Gen[r] Node>,
) -> Unit {
    let old_head = *head;
    let _ = gen_set[pa](g, Node { key: key, prev: None<Gen[r] Node>, next: old_head });
    match old_head {
        Some(oh) => {
            let ohv = gen_get[pa](oh);
            let _ = gen_set[pa](oh, Node { key: ohv.key, prev: Some<Gen[r] Node>(g), next: ohv.next });
            ()
        },
        None => *tail = Some<Gen[r] Node>(g),
    };
    *head = Some<Gen[r] Node>(g)
}
fn sum_order<r: region>[pa: Panic](head: Option<Gen[r] Node>) -> Int {
    let cur = head;
    let acc = 0;
    loop {
        match cur {
            Some(g) => {
                let n = gen_get[pa](g);
                acc = acc *% 10 +% n.key;
                cur = n.next
            },
            None => break acc,
        }
    }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let head = None<Gen[p] Node>;
    let tail = None<Gen[p] Node>;
    let n1 = gen_new(p, Node { key: 1, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n1, 1, &mut head, &mut tail);
    let n2 = gen_new(p, Node { key: 2, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n2, 2, &mut head, &mut tail);
    let n3 = gen_new(p, Node { key: 3, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n3, 3, &mut head, &mut tail);
    // Touch n2: unlink from middle and re-insert at front -> order 2, 3, 1.
    let _ = unlink[pn](n2, &mut head, &mut tail);
    push_front[pn](n2, 2, &mut head, &mut tail);
    // Evict LRU tail (n1): unlink and free its slot, then allocate n4 (reusing slot) and insert at front -> order 4, 2, 3.
    let _ = unlink[pn](n1, &mut head, &mut tail);
    let evicted = gen_free[pn](p, n1);
    if evicted.key == 1 {
        if gen_live(p, n1) { () } else { event("evict_1") }
    } else {
        ()
    };
    let n4 = gen_new(p, Node { key: 4, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n4, 4, &mut head, &mut tail);
    // Touch n3 (now tail) and move to front, then touch n4 back to front -> order 4, 3, 2.
    if coin() {
        let _ = unlink[pn](n3, &mut head, &mut tail);
        push_front[pn](n3, 3, &mut head, &mut tail);
        let _ = unlink[pn](n4, &mut head, &mut tail);
        push_front[pn](n4, 4, &mut head, &mut tail)
    } else {
        let _ = unlink[pn](n3, &mut head, &mut tail);
        push_front[pn](n3, 3, &mut head, &mut tail);
        let _ = unlink[pn](n4, &mut head, &mut tail);
        push_front[pn](n4, 4, &mut head, &mut tail)
    };
    event("head_4");
    let res = sum_order[pn](head);
    destroy p;
    res
}
