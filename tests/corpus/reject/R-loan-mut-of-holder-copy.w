// corpus.md §5.S.4 R-loan-mut-of-holder-copy ❌ R-Loan: the copy of `ww: &mut &mut Pt` into `K { w: ww, … }` is the reborrow `&mut *ww`, whose loan of `*ww` lends what the `&mut` there points to: it ends `p = &(**ww).x` (decision 13710)
// A copy of an `&mut` out of `ww` reborrows (R-Loan clause 14), so it ends what the `&mut` it borrows ends. Base ended only loans of `*ww`'s own place and `take` wrote `o.x` under the read of `*k.p`. Rust refuses it (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut Pt, p: &Int }
fn take(k: K) -> Int { (**k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let w = &mut o;
    let ww = &mut w;
    let p = &(**ww).x;
    take(K { w: ww, p: p })
}
