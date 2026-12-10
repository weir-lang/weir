// corpus.md §5.V A-atomic-ptr-treiber ✅ R-AtomicOrd: a Treiber stack's push and pop over `Atomic[Ptr[heap] Node]` with `compare_exchange`, explored across `par` (decision 2000)
// Each branch takes its node from a cell of its own, writes it, links it with a `Release` CAS onto `head` and pops one node with an `Acquire` load and an `AcqRel` CAS; the node's fields are written before the publishing CAS and read after the acquiring load, so no path races, and `ptr_null` ends the list. The popped values sum to 3 on every path (value 3).
//~ OUTCOME value 3
//~ EVERY value 3
effect E { tail op run() -> Int; }
struct Node: forget { val: Int, next: Ptr[heap] Node }
fn stack_push(head: &Atomic[Ptr[heap] Node], n: Ptr[heap] Node) -> Unit {
    loop {
        let top = atomic_load(head, Relaxed);
        let v = unsafe { let r = ptr_ref(n); (*r).val };
        unsafe { ptr_write(n, Node { val: v, next: top }) };
        match compare_exchange(head, top, n, Release, Relaxed) {
            Ok(_) => break,
            Err(_) => (),
        }
    }
}
fn stack_pop(head: &Atomic[Ptr[heap] Node]) -> Int {
    loop {
        let top = atomic_load(head, Acquire);
        if ptr_is_null(top) { break 0 } else { () };
        let next = unsafe { let r = ptr_ref(top); (*r).next };
        match compare_exchange(head, top, next, AcqRel, Acquire) {
            Ok(p) => break unsafe { let r = ptr_ref(p); (*r).val },
            Err(_) => (),
        }
    }
}
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let a = alloc_raw<Node>[al](1usize);
        let b = alloc_raw<Node>[al](1usize);
        unsafe {
            ptr_write(a, Node { val: 1, next: ptr_null<Node>() });
            ptr_write(b, Node { val: 2, next: ptr_null<Node>() });
        };
        let head = atomic<Ptr[heap] Node>(ptr_null<Node>());
        let sum = atomic(0);
        let ca = atomic(a);
        let cb = atomic(b);
        par[th] i in 0..2 {
            let n = if i == 0 { atomic_load(&ca, Relaxed) } else { atomic_load(&cb, Relaxed) };
            stack_push(&head, n);
            let v = stack_pop(&head);
            let old = fetch_add(&sum, v, SeqCst);
            ()
        };
        unsafe {
            free_raw[fr](a, 1usize);
            free_raw[fr](b, 1usize);
        };
        atomic_load(&sum, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
