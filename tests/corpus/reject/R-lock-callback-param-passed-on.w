// corpus.md §5.V R-lock-callback-param-passed-on ❌ R-Envelope
// `crit` calls its callback `f` from a closure it hands to `with_lock`, and `outer` passes its own callback `g` on to `crit`, twice: both records say `runs under a lock` (the two calls' records joined), so `main`'s closure, which suspends under a handler it installs, is rejected at its call of `outer` (R-Envelope clause 8; decision 3640).
//~ ERROR R-Envelope @10
effect Y { linear op y() -> Unit; }
handler K for Y shared { linear y() cont k { resume k(()) } }
fn crit[l: Lock](m: &Mutex[Int], f: fn(&mut Int) -> Int) -> Int { l.with_lock(m, |p: &mut Int| -> Int { f(p) +% 1 }) }
fn outer[l: Lock](m: &Mutex[Int], g: fn(&mut Int) -> Int) -> Int { crit[l](m, g) +% crit[l](m, g) }
fn main[l: Lock]() -> Int {
    let m = mutex(0);
    outer[l](&m, |p: &mut Int| -> Int { with w = K { w.y() }; *p })
}
