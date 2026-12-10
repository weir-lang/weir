// corpus.md §5.V R-lock-callback-installs-suspend ❌ R-Envelope
// A `with_lock` callback suspends under a handler `K` it installs itself, so no S edge leaves it, but the suspension is a scheduling point inside the critical section, where the executor may run another task, which may lock the mutex again, or move the task with the lock-holding frames (R-LockEnvelope, R-Envelope clause 8, as R-AllocNoSuspend clause 1 for an allocator; decision 3640). Static: alone it runs clean.
//~ ERROR R-Envelope @8
effect Y { linear op y() -> Unit; }
handler K for Y shared { linear y() cont k { resume k(()) } }
fn main[l: Lock]() -> Int {
    let m = mutex(0);
    l.with_lock(&m, |p: &mut Int| -> Int { with w = K { w.y() }; *p })
}
