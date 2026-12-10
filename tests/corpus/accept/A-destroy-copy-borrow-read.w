// corpus.md §5.Q A-destroy-copy-borrow-read ✅ `let n = 3; let r = &n; destroy n; *r`

// a borrow taken before `destroy` of a copy local reads it after (decision 124; object-liveness before). Value 3. `destroy` of a copy value destroys a copy: a borrow taken before it still reads the local.
//~ OUTCOME value 3
fn main() -> Int {
    let n = 3;
    let r = &n;
    destroy n;
    *r
}
