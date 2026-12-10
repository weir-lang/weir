// corpus.md §5.S.4 A-loan-mut-of-holder-disjoint ✅ value 6: R-loan-mut-of-holder-handed's neighbour, `wx = &mut o.x` and `py = &o.y` two locals, `K { w: &mut wx, p: py }` handed whole: the loan of `wx` lends `o.x` alone, the place its `&mut`'s loan lends, so `py` lives (decision 13710)
// What a loan of a place holding `&mut`s lends is the places their own loans lend, a field path kept, not the storage whole. Rust accepts it.
//~ OUTCOME value 6
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut Int, p: &Int }
fn take(k: K) -> Int { **k.w = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 1 };
    let wx = &mut o.x;
    let py = &o.y;
    take(K { w: &mut wx, p: py }) +% o.x
}
