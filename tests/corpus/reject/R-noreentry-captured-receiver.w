// corpus.md §5.J R-noreentry-captured-receiver ❌ R-NoReentry clause 10: a closure hands an op of the `a` it captures a closure entering its own capability parameter, and the function or op it is handed to, given `a`, supplies a handler of its own over it (decision 16511)
// No signature says what a holder makes of what it is given, so entering the parameter may enter any of it. `mid` records the pair over its own parameters, which `main` supplies one instance for.
//~ ERROR R-NoReentry @18
//~ ERROR R-NoReentry @19
//~ ERROR R-NoReentry @20
//~ ERROR R-NoReentry @21
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
handler FP[o: P] for P { tail p(f: fn() -> Int) { f() } tail q() { o.q() } }
effect O { tail op o(j: fn[c: P any]() -> Int) -> Int; }
handler HO[q: P] for O { tail o(j: fn[c: P any]() -> Int) { with x = FP[q] { j[x]() } } }
fn over[q: P](j: fn[c: P any]() -> Int) -> Int { with x = FP[q] { j[x]() } }
fn deeper[q: P](j: fn[c: P any]() -> Int) -> Int { over[q](j) }
fn mid[b: P, q: P]() -> Int { over[q](fn[c: P any] || -> Int { b.p(|| -> Int { c.q() }) }) }
fn main() -> Int { with a = HP(0) {
    let v1 = over[a](fn[c: P any] || -> Int { a.p(|| -> Int { c.q() }) });
    let v2 = deeper[a](fn[c: P any] || -> Int { a.p(|| -> Int { c.q() }) });
    let v3 = with o = HO[a] { o.o(fn[c: P any] || -> Int { a.p(|| -> Int { c.q() }) }) };
    v1 +% v2 +% v3 +% mid[a, a]()
} }
