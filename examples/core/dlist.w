// dlist: a doubly linked list in a pool region, with removal from the middle, the head and the tail.
//
// Every node lives in one `pool[al]()`; `next` and `prev` are generation-checked handles, so a
// link never dangles. `push_back` appends a node. `remove` relinks the two neighbours (or the
// head and the tail) and frees the node's slot. A handle to a removed node is stale: `gen_live`
// reports it without panicking, and a read through it performs `Panic`, which the `Stale`
// handler catches and answers with -1 instead of halting the run.
//
// `remove` frees through `p: &Pool`, a parameter borrowing the pool owner: the handles it is
// given name the region `p` it borrows, so `gen_free[pa](p, g)` takes the node out there.
//
//   weir run examples/core/dlist.w     its output is at the end of the file
//   weir explore examples/core/dlist.w no violation on any path

struct Node: forget copy {
    key: Int,
    prev: Option<Gen[home] Node>,
    next: Option<Gen[home] Node>,
}

handler Stale for Panic {
    raise panic(m: Str) { event("stale read caught"); 0 -% 1 }
}

fn push_back<r: region>[pa: Panic](
    g: Gen[r] Node,
    head: &mut Option<Gen[r] Node>,
    tail: &mut Option<Gen[r] Node>,
) -> Unit {
    let key = gen_get[pa](g).key;
    let old_tail = *tail;
    gen_set[pa](g, Node { key: key, prev: old_tail, next: None<Gen[r] Node> });
    match old_tail {
        Some(ot) => {
            let otv = gen_get[pa](ot);
            gen_set[pa](ot, Node { key: otv.key, prev: otv.prev, next: Some<Gen[r] Node>(g) });
        },
        None => *head = Some<Gen[r] Node>(g),
    };
    *tail = Some<Gen[r] Node>(g)
}

fn remove[pa: Panic](
    p: &Pool,
    g: Gen[p] Node,
    head: &mut Option<Gen[p] Node>,
    tail: &mut Option<Gen[p] Node>,
) -> Int {
    let cur = gen_get[pa](g);
    match cur.prev {
        Some(pr) => {
            let pv = gen_get[pa](pr);
            gen_set[pa](pr, Node { key: pv.key, prev: pv.prev, next: cur.next });
        },
        None => *head = cur.next,
    };
    match cur.next {
        Some(nx) => {
            let nv = gen_get[pa](nx);
            gen_set[pa](nx, Node { key: nv.key, prev: cur.prev, next: nv.next });
        },
        None => *tail = cur.prev,
    };
    let gone = gen_free[pa](p, g);
    gone.key
}

fn forward<r: region>[pa: Panic](start: Option<Gen[r] Node>) -> Int {
    let cur = start;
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

fn backward<r: region>[pa: Panic](start: Option<Gen[r] Node>) -> Int {
    let cur = start;
    let acc = 0;
    loop {
        match cur {
            Some(g) => {
                let n = gen_get[pa](g);
                acc = acc *% 10 +% n.key;
                cur = n.prev
            },
            None => break acc,
        }
    }
}

fn show(got: Int, want: Int, label: Str) -> Unit {
    if got == want { event(label) } else { event("mismatch") }
}

fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let head = None<Gen[p] Node>;
    let tail = None<Gen[p] Node>;
    let n1 = gen_new(p, Node { key: 1, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_back[pn](n1, &mut head, &mut tail);
    let n2 = gen_new(p, Node { key: 2, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_back[pn](n2, &mut head, &mut tail);
    let n3 = gen_new(p, Node { key: 3, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_back[pn](n3, &mut head, &mut tail);
    let n4 = gen_new(p, Node { key: 4, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_back[pn](n4, &mut head, &mut tail);
    let n5 = gen_new(p, Node { key: 5, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_back[pn](n5, &mut head, &mut tail);
    show(forward[pn](head), 12345, "1 2 3 4 5 forward");
    show(backward[pn](tail), 54321, "5 4 3 2 1 backward");

    let k3 = remove[pn](&p, n3, &mut head, &mut tail);
    show(k3, 3, "removed middle 3");
    show(forward[pn](head), 1245, "1 2 4 5 forward");
    show(backward[pn](tail), 5421, "5 4 2 1 backward");

    let k1 = remove[pn](&p, n1, &mut head, &mut tail);
    show(k1, 1, "removed head 1");
    show(forward[pn](head), 245, "2 4 5 forward");
    show(backward[pn](tail), 542, "5 4 2 backward");

    let k5 = remove[pn](&p, n5, &mut head, &mut tail);
    show(k5, 5, "removed tail 5");
    show(forward[pn](head), 24, "2 4 forward");
    show(backward[pn](tail), 42, "4 2 backward");

    if gen_live(p, n3) { event("n3 live") } else { event("n3 stale") };
    let stale = with pc = Stale { gen_get[pc](n3).key };
    show(stale, 0 -% 1, "stale read answered");

    let n6 = gen_new(p, Node { key: 6, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_back[pn](n6, &mut head, &mut tail);
    if gen_live(p, n3) { event("n3 live") } else { event("n3 still stale") };
    let fwd = forward[pn](head);
    let bwd = backward[pn](tail);
    show(fwd, 246, "2 4 6 forward");
    show(bwd, 642, "6 4 2 backward");
    destroy p;
    fwd *% 1000 +% bwd
}

// `weir run examples/core/dlist.w` prints:
//> outcome: value 246642
//> trace: 1 2 3 4 5 forward, 5 4 3 2 1 backward, removed middle 3, 1 2 4 5 forward, 5 4 2 1 backward, removed head 1, 2 4 5 forward, 5 4 2 backward, removed tail 5, 2 4 forward, 4 2 backward, n3 stale, stale read caught, stale read answered, n3 still stale, 2 4 6 forward, 6 4 2 backward
