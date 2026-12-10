// corpus.md §5.O.1 R-resume-reentered-clause-finally ❌ R-Edge, R-OnAbort; Core W reports R-Bound

// `park` parks the `with` body's continuation without resuming it; `finally` resumes it, and the body re-enters `pause`, whose `io.readable()` (`once`) may be cancelled: that A edge escapes `pause`, so it is the resume's, taken while `finally` owns `self.q` (R-Edge); and since it crosses the `with`, `finally` runs as cleanup (R-OnAbort). Linear monitor. Core W reports R-Bound (decisions 125, 334): inference narrows the bound that would remove the error (`io.readable: linear`), and R-Bound is at the `with` whose capability does not satisfy the handler's bounds. Vehicle (round r13000): the parked strand was a `spawn_local` child; the body parks itself instead.
//~ ERROR R-Bound @14
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; once op pause() -> Unit; }
handler Sched[io: Io](mut q: Queue[Unit, once]) for Park shared {
    once park() cont k { event("parked"); push(self.q, k); () }
    once pause() cont k { io.readable() on_abort { cancel k }; resume k(()) }
    finally { event("finally"); let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit {
    with io = LocalExecutor {
        with s = Sched[io](queue()) {
            {
                let x = 5;
                s.park();
                let y = x;
                event("body read");
                s.pause();
                ()
            };
            event("block ended");
            ()
        }
    }
}
//| effect Park { once op park() -> Unit; once op pause() -> Unit; }
//| handler Sched[io: Io](q: Queue[Unit, once]): shared for Park {
//|     once park() cont k { event("parked"); push(self.q, k); () }
//|     once pause() cont k { io.readable() on_abort { cancel k }; resume k(()) }
//|     finally { event("finally"); let k = pop(self.q); resume k(()); drop_empty(self.q) }
//| }
//| fn main() -> Unit {
//|     with io = LocalExecutor {
//|         with s = Sched[io](queue()) {
//|             {
//|                 let x = 5;
//|                 s.park();
//|                 let y = x;
//|                 event("body read");
//|                 s.pause();
//|                 ()
//|             };
//|             event("block ended");
//|             ()
//|         }
//|     }
//| }
