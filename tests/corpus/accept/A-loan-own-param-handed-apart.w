// corpus.md §5.J A-loan-own-param-handed-apart ✅ R-Loan: R-loan-own-param-handed's neighbours whose callback or captured capability is another instance; `beside` is given that one too and names the one it calls the closure with (decision 16518)
//~ OUTCOME value 13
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
    let v1 = hand[a](|| -> Int { b.n() });
    let v2 = pass[a](|| -> Int { b.n() });
    let v3 = beside[a, b](fn[c: E any] || -> Int { let m = c.pk(); let v = b.n(); v +% *m });
    v1 +% v2 +% v3
} } }
