// corpus.md §5.W.8 A-init-break-complete ✅ R-Init: R-init-break-partial and R-init-after-break's neighbour: storage initialised whole before the `break` is complete after the loop (`value 1`)
// `s` is set field by field and `x` whole before the `break`, so the exit state has neither uninitialised.
//~ OUTCOME value 1
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc, f: Free]() -> Int {
    let x: Int = uninit;
    loop {
        let s: S = uninit;
        s.a = new[al] P { x: 1 };
        s.b = 2;
        destroy s;
        x = 1;
        break;
    };
    x
}
