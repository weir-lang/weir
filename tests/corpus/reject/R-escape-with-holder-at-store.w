// corpus.md §5.P.1 R-escape-with-holder-at-store ❌ R-Escape: `b` comes to borrow the state of `h` at line 13, inside the `with`; its exit reports `b` at that store, as a block end reports a holder, and `*b` after it reads the ended state
// The `with`'s end is one of R-Escape's scope ends (decision 2240): the instance and its state end there, and a local that outlives it and has one among its origins is reported at the store that made it so, with the `with` as the note. Kernel W fragment, so `model-diff` pins the line in `KW.check` too. Object-liveness monitor.
//~ ERROR R-Escape @13
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
effect Rv { once op get() -> &Int; }
handler RvH(n: Int) for Rv { once get() cont k { resume k(&self.n) } }
fn main() -> Int {
    let base = 7;
    let b = &base;
    with h = RvH(3) {
        let c = 1;
        b = h.get();
        c
    };
    *b
}
