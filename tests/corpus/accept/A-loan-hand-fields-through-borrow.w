// corpus.md §5.S.3 A-loan-hand-fields-through-borrow ✅ R-Loan: disjoint nested fields reached through one `&mut r`, handed together, the writer's field beside a sibling's and beside a field of another field (decision 1310; formerly R-Loan)
// Both loans are taken through `r`'s, which both places share with `s`: neither is where they meet. Value 7.
//~ OUTCOME value 7
struct In: forget { x: Int, y: Int }
struct Out: forget { c: In, d: Int }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = *x +% *y; }
fn main() -> Int {
    let s = Out { c: In { x: 1, y: 2 }, d: 4 };
    let r = &mut s;
    bump(&mut (*r).c.x, &(*r).c.y);
    bump(&mut (*r).d, &(*r).c.x);
    s.d
}
