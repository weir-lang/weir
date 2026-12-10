// corpus.md §5.S.4 R-loan-mut-pair-shared-holder ❌ R-Loan: `K { p: &mut p, w: &w }` takes `&w` beside `p = &mut (*w).x`, an exclusive borrow taken through the `&mut` that `w` holds; the shared loan of `w` lends what that `&mut` points to, so taking it ends `p`'s loan (decision 13714)
// R-loan-mut-of-holder-handed reversed: `take` writes through `**k.p` and reads `(**k.w).x`, which it receives as distinct storage. The closure `|| { *p = 3; (*w).x }` handed for `F: Fn` lowers to this literal (decision 13540's `&mut` pair). Base ended at `&w` only the exclusive loans of `w`'s own place. Rust refuses `&w` beside a live `&mut (*w).x` (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { p: &mut &mut Int, w: &&mut Pt }
fn take(k: K) -> Int { **k.p = 3; (**k.w).x }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let w = &mut o;
    let p = &mut (*w).x;
    take(K { p: &mut p, w: &w })
}
