// corpus.md §5.J R-loan-own-param-unseen-backing ❌ R-Loan: a closure holds a borrow of its own capability parameter's state where the backing of an arena its function was handed runs, and its holder calls it with a handler over a capability whose instance that backing enters (decision 16519)
// The borrow is of what the holder supplies there, made of what it was given: each function records its parameter as lent across the arena's backing, a closure as its captured capability.
//~ ERROR R-Loan @27
//~ ERROR R-Loan @29
//~ ERROR R-Loan @30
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
fn makes[t: Alloc](j: fn(&Arena) -> Int) -> Int { let r = arena[t](); let n = j(&r); destroy r; n }
fn lent[c: E](x: &Arena) -> Int { over[c](fn[q: E any] || -> Int { let m = q.pk(); let v = put(x); v +% *m }) }
fn owned[c: E](x: Arena) -> Int { let n = over[c](fn[q: E any] || -> Int { let m = q.pk(); let v = put(&x); v +% *m }); destroy x; n }
fn made[c: E, t: Alloc]() -> Int { makes[t](|x: &Arena| -> Int { over[c](fn[q: E any] || -> Int { let m = q.pk(); let v = put(x); v +% *m }) }) }
fn main[al: Alloc]() -> Int {
    with a = L(1, 0) { with b = L(1, 0) { with t = Tr[al, a] {
        let r = arena[t]();
        let v1 = lent[a](&r);
        destroy r;
        let v2 = owned[a](arena[t]());
        v1 +% v2 +% made[a, t]()
    } } }
}
