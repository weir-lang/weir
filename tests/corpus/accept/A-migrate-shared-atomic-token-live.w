// corpus.md §5.R.4 A-migrate-shared-atomic-token-live ✅ As R-shared-plain-write-migrate with `n: Atomic[Int]`

// the token is portable and moves with the task. Value 1.
//~ OUTCOME value 1
effect E { tail op ping() -> Unit; }
handler H(n: Atomic[Int]) for E shared { tail ping() { let o = fetch_add(&self.n, 1, SeqCst); () } }
fn main() -> Int {
    with h = H(atomic(0)) {
        with io = WorkStealing { io.readable() };
        h.ping();
        1
    }
}
