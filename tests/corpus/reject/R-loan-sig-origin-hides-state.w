// corpus.md §5.D.1 R-loan-sig-origin-hides-state ❌ R-HandOut, R-Escape
// A function `get[e: Rd]() -> &{} Int { e.peek() }` cannot use `&{}` to hide the handler-state origin `borrows_caps` of `e.peek()` (R-Escape; receiver-loan monitor when `e.bump()` runs while the returned borrow is held).
//~ ERROR R-HandOut @7
//~ ERROR R-Escape @8
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn get[e: Rd]() -> &{} Int { e.peek() }
fn main() -> Int {
    with e = H(1) {
        let p = get[e]();
        e.bump();
        *p
    }
}
