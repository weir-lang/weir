// corpus.md §5.T R-variant-arity-mismatch ❌ W-Arity
//~ ERROR W-Arity @6
//~ ERROR W-Arity @7
enum E: forget { Pair(Int, Int), UnitV }
fn main() -> Int {
    let a = Pair(1);
    let b = Pair;
    0
}
