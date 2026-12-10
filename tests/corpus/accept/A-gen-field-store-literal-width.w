// corpus.md §5.K.54 A-gen-field-store-literal-width ✅ R-IntLit: a literal stored into a node reached through a `Gen` field takes the field's width
// (kills `src/check/places.rs:75:13: delete match arm Cow::Owned(Ty::RRef(_, u) | Ty::Rc(_, u) | Ty::Gen(_, u)) in PurePlace<'c>::deref`) `l.g`'s type is the field's, `Gen[pl] Node` read off `L[pl]`; through it the place `(*[pn] l.g).key` is a `u8`. Value 5.
//~ OUTCOME value 5
struct Node: forget copy { key: u8 }
struct L: forget copy { g: Gen[home] Node }
fn main[al: Alloc, pn: Panic]() -> u8 {
    let pl = pool[al]();
    let l = L { g: gen_new(pl, Node { key: 1u8 }) };
    (*[pn] l.g).key = 5;
    let k = (*[pn] l.g).key;
    destroy pl;
    k
}
