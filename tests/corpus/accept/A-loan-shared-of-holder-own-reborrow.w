// corpus.md §5.S.4 A-loan-shared-of-holder-own-reborrow ✅ value 82: `t.q = &mut (*t.w).x` stores into `t` a reborrow through its own `&mut`, then `r = &t` is taken while `t.q` is read in place: a shared borrow of `t` ends no exclusive loan `t` holds itself (decisions 13710, 13714)
// R-Loan clause 14's shared half spares the loans the storage holds itself, as a use of `t` does: a shared borrow writes through none of the `&mut`s it reaches, and every form that hands `t` on or writes through it is refused (R-escape-self-reborrow-handed). Review r13701-closure2's k08.
//~ OUTCOME value 82
struct Pt: forget copy { x: Int, y: Int }
struct T: forget { w: &mut Pt, q: &mut Int }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let t = T { w: &mut o, q: &mut z };
    t.q = &mut (*t.w).x;
    let r = &t;
    let v = *t.q;
    v +% (*(*r).w).x
}
