// corpus.md §5.M.3 R-reentry-child-crosses-hold ❌ R-Envelope, R-NoReentry

// The callback that `p.park` runs re-enters `p` while the parked continuation holds `p`'s `with`: `p` armed before `park`, its `p.stop()` suspends outside the body of `p`'s handler (ambient monitor, which R-NoReentry carries). Vehicle (round r13000): the callback ran this as an inline `spawn_local` child on the default path; it now calls it directly, and the deferred path, which no task has, is gone.
//~ ERROR R-Envelope @11
//~ ERROR R-NoReentry @20
//~ UNCHECKED violation ambient
struct L: linear { v: Int }
effect Park { once op park(g: fn() -> Unit) -> Unit; tail op arm() -> Unit; tail op armed() -> Bool; once op stop() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
handler H[t: Throw](mut q: Queue[Unit, once], mut ready: Bool) for Park shared {
    once park(g: fn() -> Unit) cont k { push(self.q, k); let l = L { v: 1 }; g(); discard l; let j = pop(self.q); resume j(()) }
    tail arm() { self.ready = true }
    tail armed() { self.ready }
    once stop() cont k { cancel k; t.throw("stop") }
    finally { drop_empty(self.q) }
}
fn main() -> Unit {
    with c = Catch {
        with p = H[c](queue(), false) {
            p.arm(); p.park(|| -> Unit {
                if p.armed() { p.stop() } else { () };
                p.arm()
            });
            event("parent-done")
        }
    }
}
