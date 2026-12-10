// corpus.md §5.U R-migrate-return-through-finally ❌ R-Migrate, W-ExplicitDrop
//~ ERROR R-Migrate @10
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation migration
// `return rc[alloc](1)` crosses `with h = H[io]`, whose `finally` suspends on `io.readable()` under `WorkStealing`: the returned `Rc[heap] Int` is held pending across `finally`'s migration point (R-Migrate).
effect E { tail op ping() -> Unit; }
handler H[io: Io] for E { tail ping() { () } finally { io.readable() } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let f = || -> Rc[heap] Int { with h = H[io] { return rc[alloc](1) } };
        let r = f();
        let v = *r; destroy r; v
    }
}
