// corpus.md §5.S.6 R-rc-holder-state-replaced ❌ R-Loan: in a clause of an exclusive handler, `&*self.h` lends the state field `self.h`, which `replace(&mut self.h, …)` ends (decision 7820)
// The holder is handler state an exclusive receiver writes. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @11
//~ UNCHECKED violation object-liveness
effect E { tail op go() -> Int; }
handler H[al: Alloc[heap]](mut h: Rc[heap] Int) for E {
    tail go() {
        let s = &*self.h;
        let o = replace(&mut self.h, rc[al](7));
        destroy[al] o;
        *s
    }
    finally { let x = self.h; destroy[al] x }
}
fn main[al: Alloc[heap]]() -> Int {
    with e = H[al](rc[al](1)) { e.go() }
}
