// corpus.md §5.K.4 R-owner-maybe-release-loan ❌ R-HandOut, R-Loan, R-Loan
// An arena over `t`, whose `free` clause performs on `p`, consumed on only some paths is released on the others while `r` borrows `p`'s state (decision 702): at the end of the block that binds it (`inner`), and at the end of a callee given it (`rel`, which `forget`s it on one path; its summary says it enters the backing of `a`). The release enters `t` and its Δ_inst wherever some path may own the owner. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @23
//~ ERROR R-Loan @32
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn rel(a: Arena) -> Unit { if coin() { forget a } else { () } }
fn inner[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let r: &Int = uninit;
        {
            let a = arena[t]();
            with a { let x = rc[a.alloc](5); destroy x; };
            if coin() { destroy a } else { () };
            r = p.peek();
        };
        *r
    } }
}
fn param[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let r = p.peek();
        rel(a);
        *r
    } }
}
fn main[al: Alloc]() -> Int { inner[al]() +% param[al]() }
