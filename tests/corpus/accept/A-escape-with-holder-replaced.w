// corpus.md §5.P.1 A-escape-with-holder-replaced ✅ R-Escape: R-escape-with-holder-at-store's neighbour: `b` borrows the state of `h` inside the `with` and is pointed back at `base` before it ends, so its origins at the exit name neither the instance nor its state
//~ OUTCOME value 10
effect Rv { once op get() -> &Int; }
handler RvH(n: Int) for Rv { once get() cont k { resume k(&self.n) } }
fn main() -> Int {
    let base = 7;
    let b = &base;
    let v = with h = RvH(3) {
        b = h.get();
        let v = *b;
        b = &base;
        v
    };
    *b +% v
}
