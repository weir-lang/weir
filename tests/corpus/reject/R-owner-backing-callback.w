// corpus.md §5.K.61 R-owner-backing-callback ❌ R-HandOut, R-Loan, R-Loan: code handed an owner by a callee or by `with_lock` allocates through it: `apply` calls its callback with its arena, and a `with_lock` callback allocates through the pool its mutex holds, each while `r` borrows `p`'s state, which `t`'s clauses enter
// A callback's body is unknown to the code that calls it, so handing it an owner may run that owner's backing there: `apply`'s summary now says it enters the backing of `a`. A closure's summary says which of its parameters' owners it uses (`ClosureSig::enters_backings`), and `with_lock` hands its callback the payload. Both calls ran `t.alloc` with nothing entering `t` (accepted at d22c4ec2, `violation[receiver-loan]`); the control-conformance oracle found the `with_lock` one (A-pool-mutex: the backing ran at the `with_lock`, which no check entered a backing at; decision 722). The `with_lock` callback's body sees the payload's backings now and enters `t` at its `gen_new` (decision 1580). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @20
//~ ERROR R-Loan @29
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Entry: forget copy { hits: Int }
fn apply(a: Arena, f: fn(Arena) -> Int) -> Int { f(a) }
fn handed[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        let r = p.peek();
        let n = apply(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; 1 });
        n +% *r
    } }
}
fn locked[al: Alloc, pn: Panic, l: Lock]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let m = mutex(pool[t]());
        let r = p.peek();
        let n = l.with_lock(&m, |q: &mut Pool| -> Int {
            let g = gen_new(*q, Entry { hits: 1 });
            (*[pn] g).hits
        });
        let v = n +% *r;
        destroy m;
        v
    } }
}
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int { handed[al]() +% locked[al, pn, l]() }
