// corpus.md §5.S.2 R-frozen-state-borrow-ordered-against-entry-outside-mut ❌ R-HandOut, R-Par, R-Loan: R-frozen-state-borrow-ordered-against-entry with `x` written through an `&mut x` taken before the `with` rather than through an op result of `h`
// Since decision 7840 the write through `w = h.get()` after `h.tick()` is receiver-loan on every path, so this form keeps the order of `p`'s making against `h`'s entry observable to frozen-referent (decision 7843): where branch 1 enters `tick` before branch 0 makes `p`, `*p` meets the write; the read of `h`'s entry stamp `access_in` notes keeps sleep sets from pruning that path (`reduction_agrees`).
//~ ERROR R-HandOut @11
//~ ERROR R-Par @18
//~ ERROR R-Par @20
//~ ERROR R-Par @23
//~ ERROR R-Loan @25
//~ ERROR R-Par @25
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; tail op tick() -> Unit; }
handler S(mut r: &mut Int) for Rd shared cross { tail peek() { &*self.r } tail tick() { } }
fn main[th: Threads]() -> Int {
    let x = 1;
    let y = 0;
    let w = &mut x;
    with h = S(&mut x) {
        let p = &y;
        par[th] i in 0..2 {
            if i == 0 {
                p = h.peek()
            } else {
                let a = atomic(0);
                h.tick();
                let o = atomic_load(&a, SeqCst);
                *w = 5
            }
        };
        *p
    }
}
