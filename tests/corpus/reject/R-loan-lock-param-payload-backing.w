// corpus.md §5.K.155 R-loan-lock-param-payload-backing ❌ R-HandOut, R-Loan: `grow`'s `with_lock` callback allocates through the pool in a mutex its parameter borrows, whose backing `grow` does not see: its summary says it enters the backing of `m`, so `main` enters `t` at `grow(&m)` while `r` borrows `p`'s state
// A lock's callback enters the payload's backings in view where it uses the payload's owners (decision 1580); one out of view there is the caller's, which the lock says by marking what the payload is reached through (`Marks::backed`). A mutant dropping that mark accepts this (`violation[receiver-loan]`). Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @25
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Entry: forget copy { hits: Int }
fn grow[l: Lock](m: &Mutex[Pool]) -> Int {
    l.with_lock(m, |q: &mut Pool| -> Int {
        let g = gen_new(*q, Entry { hits: 0 });
        0
    })
}
fn main[al: Alloc, l: Lock]() -> Int {
    with p = P(1) {
        with t = Tr[al, p] {
            let m = mutex(pool[t]());
            let r = p.peek();
            let n = grow[l](&m);
            let k = *r;
            destroy m;
            k +% n
        }
    }
}
