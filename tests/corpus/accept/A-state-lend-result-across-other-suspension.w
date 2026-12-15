// corpus.md §5.S.2 A-state-lend-result-across-other-suspension ✅ value 1: an exclusive instance's result held across another handler's suspension and read, with no use of the instance between
// The result borrows the state (decision 7805); nothing uses the instance while it lives.
//~ OUTCOME value 1
effect Y { linear op wait() -> Unit; }
handler HY for Y { linear wait() cont k { resume k(()) } }
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP(n: Int, mut b: Int) for Pk2 { tail peek() { &self.n } tail poke() { self.b = 7 } }
fn main() -> Int { with y = HY { with c = HP(1, 0) { let p = c.peek(); y.wait(); *p } } }
