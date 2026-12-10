// corpus.md §5.K.54 A-shape-payload-call-through-binder ✅ R-ShapeStable: a call given `&mut *w` writes inside `*w`, so the payload binder `w` keeps its variant node
// (kills `src/check/places.rs:865:13: delete match arm ExprKind::Borrow(Mutability::Mut, place) in Checker<'p>::own_writer`) A-shape-payload-store-through-binder's store, made by a callee reborrowing the binder (R-ShapeStable clause 9). Value 7.
//~ OUTCOME value 7
enum Opt: forget copy { Full(Int), Empty }
enum Outer: forget copy { A(Opt), B }
fn clear(o: &mut Opt) -> Unit { *o = Empty }
fn main() -> Int {
    let e = A(Full(3));
    match &mut e {
        A(w) => { clear(&mut *w); match &*w { Full(y) => *y, Empty => 7 } },
        B => 0,
    }
}
