// corpus.md §5.S.2 R-loan-call-writes-beside-mut ❌ R-Loan: `w = &x`, taken while `h.r` holds `&mut x`, ends that `&mut`, so the call given `&mut h` uses an ended loan whatever its footprint (decisions 5375, 7183)
// Until decision 7183 `set_a`'s footprint `{a}`, which writes nothing behind `h.r`, left `w` live and the program was accepted. R-Loan clause 14 now holds both ways, as in Rust: an `&mut` and a shared borrow of one place are never both used. A-loan-call-writes-beside-mut keeps 5375's point through the reborrow `w = &*h.r`.
//~ ERROR R-Loan @10
struct H: destruct { a: Int, r: &mut Int }
fn set_a(h: &mut H) -> Unit { h.a = 5 }
fn main() -> Int {
    let x = 1;
    let h = H { a: 0, r: &mut x };
    let w = &x;
    set_a(&mut h);
    *w
}
