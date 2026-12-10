// corpus.md §5.V R-lock-callback-param-installs-suspend ❌ R-Envelope
// `crit` runs its callback parameter `f` under the lock, which its record says (`runs under a lock`), and `main` supplies a closure that suspends under a handler it installs: the call meets the record with that closure (R-Envelope clause 8; decision 3640). Static: alone it runs clean.
//~ ERROR R-Envelope @9
effect Y { linear op y() -> Unit; }
handler K for Y shared { linear y() cont k { resume k(()) } }
fn crit[l: Lock](m: &Mutex[Int], f: fn(&mut Int) -> Int) -> Int { l.with_lock(m, f) }
fn main[l: Lock]() -> Int {
    let m = mutex(0);
    crit[l](&m, |p: &mut Int| -> Int { with w = K { w.y() }; *p })
}
