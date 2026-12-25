pub fn crit[l: Lock](m: &Mutex[Int], f: fn(&mut Int) -> Int within edges {A}) -> Int { l.with_lock(m, f) }
fn main[l: Lock]() -> Int { let m = mutex(1); crit[l](&m, |p: &mut Int| -> Int { *p }) }
