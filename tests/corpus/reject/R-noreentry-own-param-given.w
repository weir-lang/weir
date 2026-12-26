// corpus.md §5.J R-noreentry-own-param-given ❌ R-NoReentry: a closure hands an op of its own capability parameter code entering `a`, and its holder, a function that passes it on or one that calls it in a closure of its own, calls it with `a` (decision 16516)
// The holder's summary says which of the closure's parameters it is called with which of its own as. In `hand` the code entering `a` is the caller's callback.
//~ ERROR R-NoReentry @16
//~ ERROR R-NoReentry @17
//~ ERROR R-NoReentry @18
//~ ERROR R-NoReentry @19
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
fn give[q: P](j: fn[c: P any]() -> Int) -> Int { j[q]() }
fn pass[q: P](j: fn[c: P any]() -> Int) -> Int { give[q](j) }
fn nest[q: P](j: fn[c: P any]() -> Int) -> Int { give[q](fn[d: P any] || -> Int { j[d]() }) }
fn hand[q: P](g: fn() -> Int) -> Int { give[q](fn[c: P any] || -> Int { c.p(|| -> Int { g() }) }) }
fn main() -> Int { with a = HP(0) {
    let v1 = give[a](fn[c: P any] || -> Int { c.p(|| -> Int { a.q() }) });
    let v2 = pass[a](fn[c: P any] || -> Int { c.p(|| -> Int { a.q() }) });
    let v3 = nest[a](fn[c: P any] || -> Int { c.p(|| -> Int { a.q() }) });
    let v4 = hand[a](|| -> Int { a.q() });
    v1 +% v2 +% v3 +% v4
} }
