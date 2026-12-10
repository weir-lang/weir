// corpus.md §5.S.4 A-loan-mut-of-holder-with-operand-read ✅ value 41: A-loan-mut-of-holder-perform-operand-read's `with` twin, `HW(&mut h, *p)`: the `with`'s `&mut` operand is reserved while its later operand `*p` is read, so R-Loan clause 14's step does not end `p` there (decision 13871)
//~ OUTCOME value 41
struct Pt: forget copy { x: Int, y: Int }
struct H: forget { w: &mut Pt }
effect E { tail op o() -> Int; }
handler HW(a: &mut H, v: Int) for E { tail o() { self.v } }
fn main() -> Int {
    let o = Pt { x: 41, y: 2 };
    let h = H { w: &mut o };
    let p = &(*h.w).x;
    with hw = HW(&mut h, *p) { hw.o() }
}
