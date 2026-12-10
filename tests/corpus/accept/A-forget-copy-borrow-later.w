// corpus.md §5.Q A-forget-copy-borrow-later ✅ `let n = 3; forget n; let r = &n; *r`

// a copy local consumed by `forget` is still borrowable (decision 124; object-liveness before). Value 3.
//~ OUTCOME value 3
fn main() -> Int {
    let n = 3;
    forget n;
    let r = &n;
    *r
}
