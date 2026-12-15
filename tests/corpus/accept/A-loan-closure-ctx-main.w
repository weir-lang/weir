// corpus.md §5.S.4 A-loan-closure-ctx-main ✅ R-Loan: a holder of a shared and an `&mut` borrow of two sibling fields handed through a second `&mut` at the top of `main` (`emit2(&mut cc)`): the write lands on `o.x`, never on `o.y`, so the shared borrow stays (R-Loan clause 15; decision 14893)
// The twin of A-loan-closure-ctx-sibling-fields outside a closure, inside Kernel W.
struct Pt: forget copy { x: Int, y: Int }
struct Ctx: forget { width: &Int, out: &mut Int }
fn emit2(c: &mut &mut Ctx) -> Int { *(**c).out = *(**c).width; 1 }
fn main() -> Int {
    let o = Pt { x: 0, y: 0 };
    let c = Ctx { width: &o.y, out: &mut o.x };
    let cc = &mut c;
    emit2(&mut cc)
}
