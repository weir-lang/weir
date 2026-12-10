// corpus.md §5.D.1 A-home-owner-operand-borrow-local ✅ W-Name: formerly W-Name; an owner reached through a borrow local of one owner names that owner's region, for a built-in and a call alike (value 6)
// `m = &mut a` has type `&mut Pool[a;]`, so `gen_new(*m, …)` and `mk(m)` name `a` by its brand (core.md R-GenCheck clause 4, R-Home clause 6, decision 685), where decision 677 resolved `m`'s storage. Native lowering reads the brand too.
//~ OUTCOME value 6
struct Node: forget copy { key: Int, hits: Int }
fn mk(p: &mut Pool) -> Gen[p] Node { gen_new(*p, Node { key: 3, hits: 0 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let m = &mut a;
    let g = gen_new(*m, Node { key: 3, hits: 0 });
    let h = mk(m);
    let r = (*[pn] g).key +% (*[pn] h).key;
    destroy a;
    r
}
