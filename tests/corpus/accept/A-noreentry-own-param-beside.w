// corpus.md §5.J A-noreentry-own-param-beside ✅ R-NoReentry, R-Loan clause 31: R-noreentry-own-param-given's neighbours: the closure enters `a` and its own parameter, supplied `a`, one after the other, or hands an op of the parameter code entering `a` where it is supplied another instance (decision 16516)
//~ OUTCOME value 160
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
fn give[q: P](j: fn[c: P any]() -> Int) -> Int { j[q]() }
fn pass[q: P](j: fn[c: P any]() -> Int) -> Int { give[q](j) }
fn nest[q: P](j: fn[c: P any]() -> Int) -> Int { give[q](fn[d: P any] || -> Int { j[d]() }) }
fn hand[q: P](g: fn() -> Int) -> Int { give[q](fn[c: P any] || -> Int { c.p(|| -> Int { g() }) }) }
fn main() -> Int { with a = HP(0) { with b = HP(0) {
    let v1 = give[a](fn[c: P any] || -> Int { let v = c.p(|| -> Int { 1 }); v +% a.q() });
    let v2 = pass[a](fn[c: P any] || -> Int { a.q() +% c.q() });
    let v3 = nest[b](fn[c: P any] || -> Int { c.p(|| -> Int { a.q() }) });
    let v4 = hand[b](|| -> Int { a.q() });
    v1 +% v2 +% v3 +% v4
} } }
