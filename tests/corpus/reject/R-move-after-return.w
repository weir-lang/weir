// corpus.md §5.D.1 R-move-after-return ❌ W-Move (clause 2): code no path reaches is checked in the state the path before it ended in, so a value moved before the `return` is moved after it
//~ ERROR W-Move @8
struct Tok: linear { n: Int }
fn main() -> Int {
    let t = Tok { n: 1 };
    discard t;
    return 1;
    discard t;
    3
}
