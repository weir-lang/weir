// corpus.md §5.S.4 R-loan-mut-of-holder-handed ❌ R-Loan: `K { w: &mut w, p: p }` takes `&mut w` beside `p = &(*w).x`, a borrow taken through the `&mut` that `w` holds; the loan of `w` lends what that `&mut` points to, so taking it ends `p`'s loan and the literal's use of `p` is R-Loan (decision 13710)
// `take` writes through `**k.w` and reads `*k.p`, which it receives as distinct storage. Base ended at `&mut w` only the loans of `w`'s own place, so the pair passed whole and `take` wrote `o.x` under the read: the struct a closure handed for a generic `F: Fn` parameter lowers to (decisions 13431, 13540). Rust refuses `&mut w` beside `&(*w).x` (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut Pt, p: &Int }
fn take(k: K) -> Int { (**k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let w = &mut o;
    let p = &(*w).x;
    take(K { w: &mut w, p: p })
}
