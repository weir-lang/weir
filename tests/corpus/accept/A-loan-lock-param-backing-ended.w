// corpus.md §5.K.65 A-loan-lock-param-backing-ended ✅ R-Loan: R-loan-lock-param-backing's neighbour: the caller reads `r` before the call whose callback allocates through the pool, so no borrow of `p`'s state is live when `t` enters it (decision 7169)
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Entry: forget copy { hits: Int }
fn crit[l: Lock](m: &Mutex[Pool], f: fn(&mut Pool) -> Int) -> Int { l.with_lock(m, f) }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    with p = P(1, 0) {
        with t = Tr[al, p] {
            let m = mutex(pool[t]());
            let r = p.peek();
            let s = *r;
            let n = crit[l](&m, |q: &mut Pool| -> Int {
                let g = gen_new(*q, Entry { hits: 0 });
                (*[pn] g).hits
            });
            destroy m;
            s +% n
        }
    }
}
