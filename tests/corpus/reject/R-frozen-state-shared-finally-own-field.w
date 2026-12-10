// corpus.md §5.S.2 R-frozen-state-shared-finally-own-field ❌ R-Loan: a `shared` handler's `finally` borrows its `mut` field, writes it and reads the borrow
// The open spot backlog L23 item 18 leaves: a borrow a `finally` makes of a `shared` instance's state (`Access::fin`) is `Fresh::Yes`, which freezes nothing of the state's own storage, since a clause of the instance entered before the borrow was taken carries no entry stamp after it and may write that storage (R-Loan clause 4; core.md §8.23 [GAP]s). So the unchecked run traces `five`, the value written, where reading before the write traces `one`.
//~ ERROR R-Loan @8
//~ UNCHECKED outcome
effect E { tail op go() -> Int; }
handler H(mut x: Int) for E shared {
    tail go() { self.x }
    finally { let p = &self.x; self.x = 5; if *p == 5 { event("five") } else { event("one") } }
}
fn main() -> Int { with h = H(1) { h.go() } }
