// corpus.md §5.O.3 A-discard-linear-nested-linear ✅ R-Linear

// A linear value whose fields hold only a linear value and an `Int`, with no glue and no box, may be discarded (value 1).
//~ OUTCOME value 1
struct M: linear { x: Int }
struct L: linear { m: M, n: Int }
fn main() -> Int {
    let l = L { m: M { x: 1 }, n: 1 };
    discard l;
    1
}
