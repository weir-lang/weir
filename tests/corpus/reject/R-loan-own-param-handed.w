// corpus.md §5.J R-loan-own-param-handed ❌ R-Loan: a closure holds a borrow of its own capability parameter's state across a callback of its function or a use of what it captures, and its holder calls it with the instance that enters, or with a handler over it (decision 16518)
//~ ERROR R-Loan @23
//~ ERROR R-Loan @24
//~ ERROR R-Loan @25
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect E { tail op go(f: fn() -> Int) -> Int; tail op pk() -> &Int; tail op n() -> Int; }
handler L(m: Int, mut n: Int) for E { tail go(f: fn() -> Int) { let q = &mut self.n; let v = f(); *q = *q +% 1; v +% *q } tail pk() { &self.m } tail n() { self.n = self.n +% 1; self.n } }
handler W[i: E] for E { tail go(f: fn() -> Int) { f() } tail pk() { i.pk() } tail n() { i.n() } }
handler Tr[up: Alloc, k: E] for Alloc region up {
    tail alloc(l: Layout) { let r = k.n(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.n(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn put(r: &Arena) -> Int { let v = alloc_ref(r, V { x: 1 }); v.x }
fn give[c: E](j: fn[q: E any]() -> Int) -> Int { j[c]() }
fn over[c: E](j: fn[q: E any]() -> Int) -> Int { with y = W[c] { j[y]() } }
fn hand[d: E](g: fn() -> Int) -> Int { give[d](fn[c: E any] || -> Int { let b = c.pk(); let v = g(); v +% *b }) }
fn pass[d: E](g: fn() -> Int) -> Int { over[d](fn[c: E any] || -> Int { let b = c.pk(); let v = g(); v +% *b }) }
fn beside[c: E, e: E](j: fn[q: E any]() -> Int) -> Int { let v = e.n(); v +% j[c]() }
fn main() -> Int { with a = L(1, 0) { with b = L(1, 0) {
    let v1 = hand[a](|| -> Int { a.n() });
    let v2 = pass[a](|| -> Int { a.n() });
    let v3 = beside[a, b](fn[c: E any] || -> Int { let m = c.pk(); let v = a.n(); v +% *m });
    v1 +% v2 +% v3
} } }
