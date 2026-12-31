// corpus.md §5.P.1 R-bound-once-result-deps ❌ R-Escape

// `fn get[c: Rd]() -> &Int { c.peek() }` is supplied `handler H(r: &Int) for Rd { once peek() cont k { resume k(self.r) } }` with `self.r = &x`. `q = get[h]()` keeps the result past `x`'s block. In `get` the op result may borrow anything of the instance; the caller, which knows `h`'s clauses, takes what they lend, what `self.r` borrows: R-Escape where `x` ends (decision 17136). Borrow-liveness monitor (§8.10).
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
effect Rd { once op peek() -> &Int; }
handler H(r: &Int) for Rd { once peek() cont k { resume k(self.r) } }
fn get[c: Rd]() -> &Int { c.peek() }
fn main() -> Int {
    let y = 1;
    let q = &y;
    {
        let x = 5;
        with h = H(&x) { q = get[h](); 0 };
        ()
    };
    *q
}
