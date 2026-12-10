// corpus.md §5.K.55 A-owner-brand-let-annotation-keeps ✅ W-Type: `let b: Pool = a` keeps `a`'s brand, so `a`'s handles stay valid through `b` (value 4)
// An unbranded annotation admits the branded init and keeps its brand (R-Owner, decision 685), so `b` owns region `a`: `g` is read after the move and checked against `b`. (kills `src/check/block.rs:202:33: delete match arm (Ty::Owner(_, None, _), Some(r)) in Checker<'p>::check_block_inner`)
//~ OUTCOME value 4
struct Node: forget copy { key: Int, hits: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let g = gen_new(a, Node { key: 3, hits: 0 });
    let b: Pool = a;
    let r = (*[pn] g).key;
    let h = gen_new(b, Node { key: 4, hits: 0 });
    let s = r +% if gen_live(b, g) { 1 } else { 0 };
    destroy b;
    s
}
