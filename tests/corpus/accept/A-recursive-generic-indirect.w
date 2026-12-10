// corpus.md §5.L.12 A-recursive-generic-indirect ✅ Recursion through generic fields and payloads is finite behind an `Rc` or `Gen` (value 47)
// A generic struct or enum, `Option` and `Mutex` hold their argument inline, but the argument is a pointer or handle here.
// `Rc[r] T` is `destruct` (decision 399), so every type on a cycle through `Rc` is `destruct` and each value is destroyed. An `rc` in `heap` must not hold a destructing payload (R-RegionRef), so the cells live in the tracked owner `t`, which releases them.
//~ OUTCOME value 47
struct W<T: destruct>: destruct { v: T }
enum O<T: destruct>: destruct { No, Yes(T) }
struct P: destruct { x: Int, n: N }
enum N: destruct { Leaf(Int), Node(Int, W<Rc[home] P>) }
struct S: destruct { x: Int, next: O<Rc[home] S> }
enum G: destruct { E, C(Mutex[Rc[home] G]) }
struct B: forget copy { x: Int, next: Option<Gen[home] B> }
fn main[alloc: Alloc]() -> Int {
    let t: Tracked[P, S, G] = tracked_arena[alloc]();
    let p = with t { new[t.alloc] P { x: 1, n: Node(40, W<Rc[t] P[t]> { v: rc[t.alloc](P { x: 2, n: Leaf(0) }) }) } };
    let s = with t { new[t.alloc] S { x: 3, next: Yes<Rc[t] S[t]>(rc[t.alloc](S { x: 4, next: No<Rc[t] S[t]>() })) } };
    let g = alloc_ref(t, C(mutex(with t { rc[t.alloc](E) })));
    let r = match &p.n { Leaf(k) => *k, Node(k, w) => *k +% w.v.x };
    let q = match &s.next { Yes(b) => b.x, No => 0 };
    let px = p.x;
    destroy p;
    destroy s;
    destroy t;
    r +% q +% px
}
