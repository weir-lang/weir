// corpus.md §5.S.4 R-loan-mut-generic-handle-store ❌ R-Loan: `put<&mut Pt>(s, &mut o)` beside `p = &o.x`, `put<T>(s: Ref[r] T, x: T)`: a parameter declared as a handle is read with `x`'s type parameter holding borrows, so `s` counts as storage for `x`, the call writes everything through `&mut o` and ends `p`'s loan (decision 14536)
// Read from the signature alone: R-Store clause 2 refuses a callee's store of an `&mut` into `Ref` storage, and this `put` forgets its `x`, so the refusal is on the safe side and no monitor has a run to catch (no `UNCHECKED`). Pins the handle reading: with every type parameter `copy` there, as a by-value one, the call would be accepted. Rust refuses `&mut o` beside a live `&o.x` (E0502).
//~ ERROR R-Loan @10
struct Pt: forget copy { x: Int, y: Int }
fn put<T: forget, r: region>(s: Ref[r] T, x: T) -> Unit { forget x }
fn user<r: region>(s: Ref[r] &mut Pt) -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    put<&mut Pt>(s, &mut o);
    *p
}
fn main() -> Int { 0 }
