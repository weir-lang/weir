// corpus.md §5.K.14 A-loan-deref-field-borrow ✅ A borrow through a borrow field of `self` (`&(*self.src).x`) borrows what the field points at, not the handler's state, so it may be held across `resume` (R-Loan)

// (kills `src/check/walk.rs:145:5: replace self_field_path -> bool with true`)
//~ OUTCOME value ()
//~ TRACE after
struct S: forget { x: Int }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen[al: Alloc](src: &S) for Yield {
    once yield_(v: Int) cont k {
        let p = &(*self.src).x;
        let r = resume k(());
        event("after");
        let y = *p;
        r
    }
}
fn main[al: Alloc]() -> Unit { let s = S { x: 7 }; with g = Gen[al](&s) { g.yield_(1) } }
//| handler Gen(src: &S) for Yield {
//|         let p = &(*self.src).x;
//|         let r = resume k(());
//|         event("after");
//|         let y = *p;
