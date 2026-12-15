// corpus.md §5.K.65 R-loan-lock-param-backing ❌ R-HandOut, R-Loan: a function hands its `&Mutex[Pool]` parameter to `with_lock` with a callback parameter, which may allocate through the pool, while its caller's `r` borrows the state of `p`, which the pool's backing `t` enters (decision 7169)
// A callback parameter's body is unknown, so `with_lock` enters the backings the payload brought as a call's argument does (R-Owner clause 9): `crit`'s summary says it enters its first argument's backings, so the call enters `t`, whose `alloc` clause enters `p` while `r` is live. Unchecked, `receiver-loan` fires where `r` is read after the callback allocated.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @20
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Entry: forget copy { hits: Int }
fn crit[l: Lock](m: &Mutex[Pool], f: fn(&mut Pool) -> Int) -> Int { l.with_lock(m, f) }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    with p = P(1) {
        with t = Tr[al, p] {
            let m = mutex(pool[t]());
            let r = p.peek();
            let n = crit[l](&m, |q: &mut Pool| -> Int {
                let g = gen_new(*q, Entry { hits: 0 });
                (*[pn] g).hits
            });
            let s = *r +% n;
            destroy m;
            s
        }
    }
}
