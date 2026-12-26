// corpus.md §5.J R-noreentry-clause-gives-param ❌ R-NoReentry: a clause calls its op argument with a capability of its Δ_inst, or hands it to `with_lock`: the perform site sees neither, and the argument may hand an op of its parameter code entering that instance (R-NoReentry clause 8; decision 16517)
// No `shared` bound admits either: which instance `j` is called with is not in the op's type, and a lock is held whatever the receiver.
//~ ERROR R-NoReentry @11
//~ ERROR R-NoReentry @12
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
effect G { tail op g(j: fn[c: P any]() -> Int) -> Int; }
effect F { tail op f(g: fn(&mut Int) -> Int) -> Int; }
handler Gives[a: P] for G { tail g(j: fn[c: P any]() -> Int) { j[a]() } }
handler Locks[l: Lock](m: Mutex[Int]) for F { tail f(g: fn(&mut Int) -> Int) { l.with_lock(&self.m, g) } }
fn main() -> Int { with a = HP(0) { with g = Gives[a] { g.g(fn[c: P any] || -> Int { c.p(|| -> Int { a.q() }) }) } } }
