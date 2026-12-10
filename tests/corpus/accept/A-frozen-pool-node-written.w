// corpus.md §5.S.2 A-frozen-pool-node-written ✅ value 6: a shared borrow of the local holding a `Gen` handle, read through to the pool node after the node is written through the handle; a pool node past a handle is no frozen referent
// `w = &g` freezes `g`, a handle, not the node it names: every copy of `g` may write the node (R-Loan clause 17), so the walk of `*[pa] *w` checks no write stamp once it enters the node (`handle_root`, core.md §8.23 *[GAP]s*), and reads the 6 written (decision 6582).
//~ OUTCOME value 6
struct S: forget { a: Int }
handler CP for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, S { a: 5 });
    let w = &g;
    let x = with pa = CP { (*[pa] g).a = 6; (*[pa] *w).a };
    destroy p;
    x
}
