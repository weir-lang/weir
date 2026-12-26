// corpus.md §5.J A-noreentry-captured-receiver-apart ✅ R-NoReentry, R-Loan clause 31: R-noreentry-captured-receiver's neighbours: the holder is given another instance, and a closure that enters its parameter after `a.p` returns (decision 16511)
//~ OUTCOME value 140
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
handler FP[o: P] for P { tail p(f: fn() -> Int) { f() } tail q() { o.q() } }
effect O { tail op o(j: fn[c: P any]() -> Int) -> Int; }
handler HO[q: P] for O { tail o(j: fn[c: P any]() -> Int) { with x = FP[q] { j[x]() } } }
fn over[q: P](j: fn[c: P any]() -> Int) -> Int { with x = FP[q] { j[x]() } }
fn deeper[q: P](j: fn[c: P any]() -> Int) -> Int { over[q](j) }
fn mid[b: P, q: P]() -> Int { over[q](fn[c: P any] || -> Int { b.p(|| -> Int { c.q() }) }) }
fn main() -> Int { with a = HP(0) { with b = HP(0) {
    let v1 = over[b](fn[c: P any] || -> Int { a.p(|| -> Int { c.q() }) });
    let v2 = deeper[b](fn[c: P any] || -> Int { a.p(|| -> Int { c.q() }) });
    let v3 = with o = HO[b] { o.o(fn[c: P any] || -> Int { a.p(|| -> Int { c.q() }) }) };
    let v4 = over[a](fn[c: P any] || -> Int { let v = a.p(|| -> Int { 1 }); v +% c.q() });
    v1 +% v2 +% v3 +% v4 +% mid[a, b]()
} } }
