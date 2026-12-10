// corpus.md §5.K.55 A-owner-brand-hole-behind-borrow ✅ W-Type: `id<&mut Pool>(&mut a)` fills the hole behind the borrow with `a`'s brand (value 3)
// The type argument's `Pool` stands behind `&mut`, a brand hole (W-Type clause 17): `T = &mut Pool[a;]`, so the argument fits and `*m` names `a`. (kills `src/check/calls.rs:317:14: replace match guard t.same_head(arg) && !matches!(t, Ty::Owner(..)) with false in filled`, `src/check/calls.rs:317:34: delete ! in filled`)
//~ OUTCOME value 3
struct Node: forget copy { key: Int, hits: Int }
fn id<T>(x: T) -> T { x }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let m = id<&mut Pool>(&mut a);
    let g = gen_new(*m, Node { key: 3, hits: 0 });
    let r = (*[pn] g).key;
    destroy a;
    r
}
