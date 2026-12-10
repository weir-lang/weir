// corpus.md §5.K.2 R-queue-dropped-full ❌ R-Linear

// A local queue that still holds `k` reaches scope end; `Queue` is linear, so the implicit drop is rejected (resume monitor: the continuation is dropped unconsumed).
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
handler Stash for Park { once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); () } }
fn main() -> Unit { with p = Stash { p.park() } }
//| once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); () }
