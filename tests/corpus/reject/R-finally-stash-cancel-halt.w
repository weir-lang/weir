// corpus.md §5.M.3 R-finally-stash-cancel-halt ❌ R-OnAbort, R-Linear, R-ContCapture

// On the executor-cancel path, `P`'s `finally` runs as cleanup of the cancel and enters `Q`, whose clause stashes the suspended cleanup in `Z` and raises: the raise, not the cancel, reaches the executor's cancel point, and the process halts as for any executor cancel. On the default path `Z` drains its queue; when `coin()` sets `keep`, `Z`'s state still holds the continuation when its `with` ends (resume monitor).
//~ ERROR R-ContCapture @12
//~ ERROR R-Linear @13
//~ ERROR R-OnAbort @16
//~ UNCHECKED violation resume
effect Ask { once op ask() -> Unit; }
effect Stash { tail op put(k: Cont[Unit, once]) -> Unit; }
effect Nop { tail op nop() -> Unit; }
handler Z(mut q: Queue[Unit, once], keep: Bool) for Stash {
    tail put(k: Cont[Unit, once]) { push(self.q, k) }
    finally { if self.keep { () } else { let j = pop(self.q); cancel j; drop_empty(self.q) } }
}
handler Q[z: Stash, t: Throw] for Ask { once ask() cont k { z.put(k); t.throw("x") } }
handler P[q: Ask] for Nop { tail nop() { () } finally { q.ask() } }
fn main[t: Throw]() -> Unit {
    with z = Z(queue(), coin()) {
        with io = LocalExecutor {
            with q = Q[z, t] {
                with p = P[q] { io.readable() }
            }
        }
    }
}
