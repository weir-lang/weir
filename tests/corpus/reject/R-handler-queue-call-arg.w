// corpus.md §5.K.11 R-handler-queue-call-arg ❌ R-ContCapture

// `Sched(mk())` with `fn mk() -> Queue[Unit, once] { queue() }`: only a literal `queue()` counts as empty. Conservative; no monitor fires. Only a `queue()` literal starts a handler's queue field empty; the checker does not look into `mk`, so a call result is rejected even though this one is empty (R-ContCapture).
//~ ERROR R-ContCapture @12
effect Park { once op park() -> Unit; }
fn mk() -> Queue[Unit, once] { queue() }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Int {
    with p = Sched(mk()) { p.park() };
    0
}
