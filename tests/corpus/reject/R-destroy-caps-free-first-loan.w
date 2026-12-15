// corpus.md §5.K.3 R-destroy-caps-free-first-loan ❌ R-HandOut, R-Loan: `destroy[fa] t` reclaims `t`'s heap box through `fa`, the first `Free` of `caps` serving `heap`, whose clause bumps `h` while `p` borrows its state
// The checker charged the reclaim to the innermost `Free` in scope, `fb`, while the run performed `fa`'s `free` (decision 2161); both now take `caps` first (R-DropRow clause 9).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @14
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler FA[up: Free, r: Rd] for Free region up { tail free(p: Mem[_]) { r.bump(); up.free(p) } }
handler FB[up: Free] for Free region up { tail free(p: Mem[_]) { event("fb"); up.free(p) } }
struct P: forget { x: Int }
struct Two: destruct { b: Box[heap] P }
fn main[al: Alloc, fr: Free]() -> Int {
    with h = H(1) { with fa = FA[fr, h] { with fb = FB[fr] {
        let t = Two { b: new[al] P { x: 1 } }; let p = h.peek(); destroy[fa] t; *p
    } } }
}
