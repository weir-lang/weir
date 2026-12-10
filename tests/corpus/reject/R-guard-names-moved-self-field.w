// corpus.md §5.L.5 R-guard-names-moved-self-field ❌ W-GuardMoved
// In `finally`, the guarded expression moves `self.n` out and then may abort at `io.readable()`, where the guard reads `self.n.x`. A guard names a field of `self` as it names a local: a crossed guard must find it still owned at each abort point (decision 329). Object-liveness monitor.
//~ ERROR W-GuardMoved @11
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H(n: N) for Get {
    tail get() { self.n.x }
    finally[c] {
        with io = LocalExecutor {
            { let m = self.n; io.readable(); () } on_abort { let w = self.n.x; () };
            ()
        }
    }
}
fn main() -> Int { with c = H(N { x: 3 }) { c.get() } }
