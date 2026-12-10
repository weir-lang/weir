// corpus.md §5.K.2 R-queue-destroy-full ❌ R-Linear

// `Queue` is linear, so `destroy q` is not a consumer, whatever the queue holds. Destroying a queue that still holds `k` drops a linear continuation (R-Linear).
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
handler Stash for Park { once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); destroy q } }
fn main() -> Unit { with p = Stash { p.park() } }
//| once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); destroy q }
