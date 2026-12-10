// corpus.md §5.L.5 R-guard-reenters-moved-self-field ❌ W-GuardMoved
// R-guard-names-moved-self-field with the guard reading `self.n` through the own capability: `c.get()` re-enters the clause that reads `self.n`, so the guard uses the fields its handler's clauses read (`reentry_deps`, decisions 34, 329). Object-liveness monitor.
//~ ERROR W-GuardMoved @11
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H(n: N) for Get {
    tail get() { self.n.x }
    finally[c] {
        with io = LocalExecutor {
            { let m = self.n; io.readable(); () } on_abort { let w = c.get(); () };
            ()
        }
    }
}
fn main() -> Int { with c = H(N { x: 3 }) { c.get() } }
