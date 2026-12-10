// corpus.md §5.K.17 A-bound-shared-state-borrow-migrate ✅ A borrow of `r`'s state is live across a migration

// `f` narrows `r` to `shared` (not `q`), which `HR` satisfies. Outcome value 4. (decision 126 mutation pass; kills `portable_cause`'s state arm and its guard)
//~ OUTCOME value 4
effect Rd { tail op peek() -> &Int; }
effect Q { tail op q() -> Unit; }
handler HR(n: Int) for Rd shared { tail peek() { &self.n } }
handler HQ for Q { tail q() { () } }
fn f[r: Rd, q: Q]() -> Int {
    q.q();
    let p = r.peek();
    with io = WorkStealing { io.readable() };
    *p
}
fn main() -> Int { with r = HR(4) { with q = HQ { f[r, q]() } } }
