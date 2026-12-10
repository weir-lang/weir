// corpus.md §5.Q A-forget-copy-read ✅ `let n = 3; forget n; n`

// `forget` of a copy value consumes a copy, as a read would, and the local keeps its value (decision 124). `weir check` accepted it before, and the interpreter moved the cell out and ran into the object-liveness monitor. `check₂` rejected it until decision 130 (its reads needed the local owned, copy or not); consuming a copy now leaves the local owned there too. Value 3.
//~ OUTCOME value 3
fn main() -> Int {
    let n = 3;
    forget n;
    n
}
