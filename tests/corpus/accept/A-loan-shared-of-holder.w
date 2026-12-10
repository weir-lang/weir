// corpus.md §5.S.4 A-loan-shared-of-holder ✅ value 42: R-loan-mut-of-holder-handed's read-only neighbour, `K { w: &w, p: p }`: a shared loan of `w` ends no shared loan through the `&mut` it holds (decision 13710)
// A shared loan of a place lends what its `&mut`s point to shared (decision 644), beside `p`'s shared loan. Rust accepts it.
//~ OUTCOME value 42
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &&mut Pt, p: &Int }
fn look(k: K) -> Int { (**k.w).y +% *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 1 };
    let w = &mut o;
    let p = &(*w).x;
    look(K { w: &w, p: p })
}
