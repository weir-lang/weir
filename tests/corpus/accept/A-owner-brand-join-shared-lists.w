// corpus.md §5.K.55 A-owner-brand-join-shared-lists ✅ W-Type: two shared borrows of one pool under different release lists join to a borrow keeping its brand (value 1)
// `p: &Pool[a; A]` and `q: &Pool[a; B]` cover neither list, so the `if` joins them by `bound`: one brand on both sides stays (W-Type clause 7), the lists unite, and `*m` names `a` for `gen_live` (R-GenCheck clause 4). (kills `src/check/mod.rs:479:22: replace match guard r == q with false in bound`)
//~ OUTCOME value 1
struct Node: forget copy { key: Int, hits: Int }
struct A: destruct { x: Int } drop { () }
struct B: destruct { x: Int } drop { () }
fn main[al: Alloc]() -> Int {
    let a = pool[al]();
    let g = gen_new(a, Node { key: 3, hits: 0 });
    let c = true;
    let p: &Pool[a; A] = &a;
    let q: &Pool[a; B] = &a;
    let m = if c { p } else { q };
    let r = if gen_live(*m, g) { 1 } else { 0 };
    destroy a;
    r
}
