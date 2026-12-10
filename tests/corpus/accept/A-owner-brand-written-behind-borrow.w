// corpus.md §5.K.55 A-owner-brand-written-behind-borrow ✅ W-Type: a brand written behind `&mut` in a `let` annotation is well-formed (value 3)
// `m: &mut Pool[a;]` writes the brand behind a borrow, where W-Type clause 2 admits it; `*m` names `a`. (kills `src/check/mod.rs:782:13: delete match arm Ty::Borrow(..) | Ty::Ptr(..) in Checker<'p>::check_ty_wf_in`)
//~ OUTCOME value 3
struct Node: forget copy { key: Int, hits: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let m: &mut Pool[a;] = &mut a;
    let g = gen_new(*m, Node { key: 3, hits: 0 });
    let r = (*[pn] g).key;
    destroy a;
    r
}
