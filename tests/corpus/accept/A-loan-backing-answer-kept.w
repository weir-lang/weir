// corpus.md §5.K.206 A-loan-backing-answer-kept ✅ R-Loan: a `once` clause that resumes and returns the `with`'s value, an arena over `Tr`, releases nothing at the `with`'s exit, so a borrow of `p`'s state live across it meets no backing
// R-loan-backing-answer-drop's `fixed` with a clause that keeps the value: its answer bound is neither quiet nor `forget`, so no clause may release the value (R-Owner clauses 9, 10) and the exit enters no backing; the value is forgotten after, which enters none either. Value 1 (decision 10862; kills `&& -> ||` in `Checker::check_with`'s `released && self.idx.may_hold_owner(bty)`).
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Q { once op a() -> Unit; }
handler Keep for Q { once a() cont k { resume k(()) } }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        let q = p.peek();
        let d = with h = Keep { h.a(); a };
        forget d;
        *q
    } }
}
