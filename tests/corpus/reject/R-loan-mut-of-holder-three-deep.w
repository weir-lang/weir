// corpus.md §5.S.4 R-loan-mut-of-holder-three-deep ❌ R-Loan: `&mut www` of `www: &mut &mut &mut Pt`, beside `p = &(***www).x`, a borrow taken through the `&mut o` that `w` holds three levels down; the exclusive loan of `www` lends what every `&mut` held below it points to, so it ends `p`'s loan (decision 13710)
// The `&mut`s held at the borrowed place are all those below it, `&mut ww`, `&mut w` and `&mut o`, none behind a shared borrow; the mutation pass's survivor that read every exclusive loan held there as behind one (`frozen` built from exclusive loans) accepted this. Base accepted it and `take` wrote `o.x` under the read of `*k.p`. Rust refuses it (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut &mut &mut Pt, p: &Int }
fn take(k: K) -> Int { (****k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let w = &mut o;
    let ww = &mut w;
    let www = &mut ww;
    let p = &(***www).x;
    take(K { w: &mut www, p: p })
}
