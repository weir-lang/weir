// corpus.md §5.K.203 R-project-temporary-box-of-box-linear ❌ R-Linear: a field projected out of a temporary box holding a box of a linear struct consumes the struct only in part, as out of a single box (hole, decision 6630)
// Unchecked, the projection reaches the linear struct through both boxes and the linear monitor fires there.
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
struct L: linear { n: Int, m: Int }
fn main[al: Alloc]() -> Int {
    (new[al] (new[al] L { n: 1, m: 2 })).n
}
