// corpus.md §5.S.4 A-loan-closure-ctx-sibling-fields ✅ R-Loan: a holder of a shared and an `&mut` borrow of two sibling fields (`Ctx { width: &o.y, out: &mut o.x }`) handed through a second `&mut` (`emit2(&mut cc)`, `cc = &mut c`) inside a closure: the write lands on `o.x`, never on `o.y`, so the shared borrow stays (R-Loan clause 15; decision 14893)
// Accepted at e14b091f4, refused by decision 14890 until decision 14893 (R-Loan @9): a capture is its own origin in the closure's body (W-ClosureBorrow), and that was read as a local depending on itself (R-Escape clause 4), whose loans the write ends. Only a store makes one so. Rust accepts its twin; A-loan-closure-ctx-main is the same call at the top of `main`.
struct Pt: forget copy { x: Int, y: Int }
struct Ctx: forget { width: &Int, out: &mut Int }
fn emit2(c: &mut &mut Ctx) -> Int { *(**c).out = *(**c).width; 1 }
fn main() -> Int {
    let o = Pt { x: 0, y: 0 };
    let c = Ctx { width: &o.y, out: &mut o.x };
    let g = || -> Int { let cc = &mut c; emit2(&mut cc) };
    g()
}
