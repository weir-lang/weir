// corpus.md §5.S.4 R-loan-mut-of-holder-let ❌ R-Loan: `let ww = &mut w` beside `p = &(*w).x` ends `p`'s loan, taken through the `&mut` that `w` holds, so the later literal `K { w: ww, p: p }` uses an ended loan (decision 13710)
// R-loan-mut-of-holder-handed with the `&mut w` bound first: its loan of `w` lends what `w`'s `&mut` points to wherever it is taken. Base accepted it and `take` wrote `o.x` under the read of `*k.p`. Rust refuses it (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut Pt, p: &Int }
fn take(k: K) -> Int { (**k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let w = &mut o;
    let p = &(*w).x;
    let ww = &mut w;
    take(K { w: ww, p: p })
}
