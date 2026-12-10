// corpus.md §5.S.4 A-loan-mut-pair-shared-holder-apart ✅ value 42: R-loan-mut-pair-shared-holder's neighbour, `p = &mut n` of storage the `&mut` that `w` holds does not point to, handed beside `&w`: the shared loan of `w` ends no loan of `n` (decision 13714)
// A shared loan of `w` lends `o`, where `w`'s `&mut` points, and nothing else. Rust accepts it.
//~ OUTCOME value 42
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { p: &mut &mut Int, w: &&mut Pt }
fn take(k: K) -> Int { **k.p = 1; (**k.w).x }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let n = 0;
    let w = &mut o;
    let p = &mut n;
    take(K { p: &mut p, w: &w }) +% n
}
