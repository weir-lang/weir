// corpus.md §5.K.4 R-loan-clause-after-resume-at-exit ❌ R-HandOut, R-Loan, R-Loan: a clause's code after its non-tail `resume` performs at the `with`'s exit, on its Δ_inst or through an arena's backing, while the `with`'s value borrows that instance's state
// `kick`'s clause resumes the body to its end, then performs on what its instance was given: on `q` directly, or through `al`, an arena's `alloc` whose backing `t` performs on `p`. That code runs at the `with`'s exit, where the `with`'s value `v` borrows `p`'s state; the exit enters the instance, its Δ_inst and their backings as a perform of `kick` does (decision 839). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @31
//~ ERROR R-Loan @39
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Park { once op kick() -> Unit; }
handler H[al: Alloc, q: Peek](mut n: Int) for Park {
    once kick() cont k {
        let v = resume k(());
        let z = q.peek();
        v
    }
}
handler Q[al: Alloc](mut n: Int) for Park {
    once kick() cont k {
        let v = resume k(());
        let m = alloc_raw<&Int>[al](1usize);
        v
    }
}
fn direct[al: Alloc]() -> Int {
    with p = P(1) {
        let v = with h = H[al, p](0) { h.kick(); p.peek() };
        *v
    }
}
fn backing[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a {
            let v = with h = Q[a.alloc](0) { h.kick(); p.peek() };
            *v
        }
    } }
}
fn main[al: Alloc]() -> Int { direct[al]() +% backing[al]() }
