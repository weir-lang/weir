// corpus.md §5.K.17 R-migrate-strict-handler-fixed ❌ R-Migrate

// A `strict` `Sched[t]` migrates by itself: R-Migrate stays in `g`. (decision 126 mutation pass; kills `sig_why`'s policy `||` → `&&` and `==` → `!=`)
//~ ERROR R-Migrate @11
effect LPark { linear op lpark() -> Unit; }
handler Napper(tag: Int) for LPark { linear lpark() cont k { resume k(()) } }
effect Sk { once op park() -> Unit; }
handler Sched[t: Throw](tag: Int) for Sk strict { once park() cont k { cancel k; t.throw("c") } }
handler Catch(tag: Int) for Throw strict { raise throw(m: Str) { event("caught") } }
fn g[t: Throw]() -> Unit {
    with n = Napper(0) { with s = Sched[t](0) { s.park(); n.lpark() } }
}
fn main() -> Int { with c = Catch(0) { g[c]() }; 1 }
