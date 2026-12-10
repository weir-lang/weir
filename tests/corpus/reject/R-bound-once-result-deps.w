// corpus.md §5.P.1 R-bound-once-result-deps ❌ R-Escape, R-Escape

// `fn get[c: Rd]() -> &Int { c.peek() }` is supplied `handler H(r: &Int) for Rd { once peek() cont k { resume k(self.r) } }` with `self.r = &x`. `q = get[h]()` keeps the result past `x`'s block. A capability parameter has no result summary (`results: None`), so its op result may borrow anything of the instance: R-Escape at the store into `q` and at `*q`. Borrow-liveness monitor (§8.10).
//~ ERROR R-Escape @15
//~ ERROR R-Escape @18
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
