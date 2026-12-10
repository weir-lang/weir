// corpus.md §5.S.2 A-loan-received-glue-callee-mm-struct-read-first ✅ value 5: R-loan-received-glue-callee-mm-struct's neighbour, `**y` read before the call (decision 7130)
// `y` is dead at the call. Value 5.
//~ OUTCOME value 5
struct S2: forget { r: &mut Int }
fn w1(x: &mut &mut S2) -> Unit { *(**x).r = 5; }
struct G: destruct { h: &mut &mut S2 } drop {
    let y = &(**self.h).r;
    let z = **y;
    w1(&mut *self.h);
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    let s = G { h: &mut m };
    destroy s;
    n
}
