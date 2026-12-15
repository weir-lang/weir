// corpus.md §5.K.65 R-closure-lock-callback-backing-loan ❌ R-HandOut, R-Loan: a `with_lock` callback allocates through the pool its `&mut` parameter lends, whose backing `t` enters `p` while `r` borrows `p`'s state
// The callback's body runs under the lock on the payload (decision 740), a parameter whose referent is the mutex's storage, depending on the backings that storage brought (decision 1580): `gen_new` enters the pool's backing `t` where it runs, and `t`'s `alloc` clause enters `p` while `r` is live (until decision 1580 the lock entered it where the body ended); so does `destroy m`, releasing the pool. The mutation fuzzer found the run-order prototype missing the first (`WEIR_MUT_SEED=20261028` mutant 187332 of A-owner-backing-routes-loan-ended); before decision 740 the closure's `enters_backings` summary carried it (receiver-loan monitor).
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @21
//~ ERROR R-Loan @24
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Entry: forget copy { hits: Int }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    with p = P(1) {
        with t = Tr[al, p] {
            let m = mutex(pool[t]());
            let r = p.peek();
            let n = l.with_lock(&m, |q: &mut Pool| -> Int {
                let g = gen_new(*q, Entry { hits: 0 });
                (*[pn] g).hits
            });
            destroy m;
            *r +% n
        }
    }
}
