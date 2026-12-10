// corpus.md §5.Q A-forget-copy-twice ✅ `let n = 3; forget n; forget n; n`

// Each consuming form of a copy value takes a copy; the local stays owned until its scope ends (decisions 124, 276), so a second `forget` is no use of a moved value. Value 3.
//~ OUTCOME value 3
fn main() -> Int {
    let n = 3;
    forget n;
    forget n;
    n
}
