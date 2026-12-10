// corpus.md §5.L.4 R-handler-ctor-borrow-moved ❌ R-Escape

// As R-handler-ctor-borrow-destroyed with `x` moved into a call (object-liveness monitor).
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
effect Get { tail op get() -> Int; }
struct P: forget { x: Int }
fn take(p: P) -> Int { p.x }
handler H(r: &P) for Get { tail get() { self.r.x } }
fn main() -> Int {
    let x = P { x: 7 };
    with h = H(&x) { let n = take(x); h.get() +% n }
}
