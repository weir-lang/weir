// corpus.md §5.L.6 A-migrate-excl-token-dead ✅ As R-migrate-excl-token-closure with `f` never called after the migration

// a dead closure holds nothing.
//~ OUTCOME value 1
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn main() -> Int {
    with h = H(0) {
        let f = || -> Unit { h.ping() };
        with io = WorkStealing { io.readable() };
        1
    }
}
//| fn main() -> Int {
//|     with h = H(0) {
//|         let f = || -> Unit { h.ping() };
//|         with io = WorkStealing { io.readable() };
//|         1
//|     }
//| }
