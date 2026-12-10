// corpus.md §5.S.4 R-loan-mut-of-holder-struct ❌ R-Loan: `&mut t` of a struct holding `w: &mut Pt`, beside `p = &(*t.w).x`, ends `p`'s loan, so `K { t: &mut t, p: p }` uses an ended loan (decision 13710)
// The holder is a struct whose field is the `&mut`: a loan of `t` lends what the `&mut`s held in `t` point to. Base accepted it and `take` wrote `o.x` under the read of `*k.p` (the closure form: review r13000's c13). Rust refuses it (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct T: forget { w: &mut Pt }
struct K: forget { t: &mut T, p: &Int }
fn take(k: K) -> Int { (*(*k.t).w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let t = T { w: &mut o };
    let p = &(*t.w).x;
    take(K { t: &mut t, p: p })
}
