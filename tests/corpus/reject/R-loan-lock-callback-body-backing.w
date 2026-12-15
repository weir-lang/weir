// corpus.md §5.K.155 R-loan-lock-callback-body-backing ❌ R-HandOut, R-Loan: a `with_lock` callback borrows `p`'s state, then allocates through the pool its parameter lends, whose backing `t` enters `p` while `r` is live
// The lock entered the payload's backings where the callback's body ended (decisions 722, 740), after `r` was dead, so this was accepted at 228c9201 and 2c86c39b and ran into `violation[receiver-loan]`. The backing is in the body's view now and entered at the `gen_new` (decision 1580). Receiver-loan monitor.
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
fn main[al: Alloc, l: Lock]() -> Int {
    with p = P(1) {
        with t = Tr[al, p] {
            let m = mutex(pool[t]());
            let n = l.with_lock(&m, |q: &mut Pool| -> Int {
                let r = p.peek();
                let g = gen_new(*q, Entry { hits: 0 });
                *r
            });
            destroy m;
            n
        }
    }
}
