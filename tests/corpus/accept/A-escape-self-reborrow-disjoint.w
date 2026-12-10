// corpus.md §5.S.2 A-escape-self-reborrow-disjoint ✅ value 41: R-escape-self-reborrow-handed's neighbour, the pair borrowing two fields of `o` side by side, neither through the other (decision 13430)
// `&o.x` and `&mut o.y` lend apart places (R-Loan clause 28), and the stored value does not depend on `s`, so `s` holds no borrow of itself. Rust accepts it.
//~ OUTCOME value 41
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Int }
fn take(v: S) -> Int { *v.w = 5; *v.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o.y };
    s.p = &o.x;
    take(s)
}
