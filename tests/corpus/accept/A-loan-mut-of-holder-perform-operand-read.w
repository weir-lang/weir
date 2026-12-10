// corpus.md §5.S.4 A-loan-mut-of-holder-perform-operand-read ✅ value 41: `he.o(&mut h, *p)` of a struct `h` holding `w: &mut Pt` beside `p = &(*h.w).x`: a perform's `&mut` operand is reserved until the perform activates it, so it ends no loan taken through the `&mut` `h` holds before the later operand `*p` is read (decision 13871)
// R-Loan clause 14's step skips every operand a call, perform or `with` reserves, not only a call's footed one; the perform's activation then writes through `&mut h`, after `*p` was read. Rust accepts the same order (two-phase borrows).
//~ OUTCOME value 41
struct Pt: forget copy { x: Int, y: Int }
struct H: forget { w: &mut Pt }
effect E { tail op o(a: &mut H, v: Int) -> Int; }
handler HE for E { tail o(a: &mut H, v: Int) { v } }
fn main() -> Int {
    let o = Pt { x: 41, y: 2 };
    let h = H { w: &mut o };
    let p = &(*h.w).x;
    with he = HE { he.o(&mut h, *p) }
}
