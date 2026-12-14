// corpus.md §5.S.4 R-loan-mut-generic-wrapper ❌ R-Loan: `g(x: &mut Pt) -> &mut Pt { id<&mut Pt>(x) }` hands its `&mut` parameter to a generic identity, which may hand it back, so `g`'s footprint on `x` is everything and `g(&mut o)` ends `p = &o.x` (decision 13705)
// The interface route of R-loan-mut-generic-id-handed: `g`'s signature is monomorphic, and base published that it writes nothing through `x` because `id` wrote nothing, so its callers, in any module, kept `p` live. Rust refuses it (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut Pt, p: &Int }
fn id<T>(x: T) -> T { x }
fn g(x: &mut Pt) -> &mut Pt { id<&mut Pt>(x) }
fn take(k: K) -> Int { (*k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    take(K { w: g(&mut o), p: p })
}
