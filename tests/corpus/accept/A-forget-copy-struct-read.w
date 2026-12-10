// corpus.md §5.Q A-forget-copy-struct-read ✅ `struct C: forget copy {}`; `let c = C {}; forget c; let d = c; forget d; 1`

// `forget` of a bitcopy struct leaks a fresh copy, so `c` is still readable (decision 124; object-liveness before). `check₂` rejected the read of `c` until decision 130, as in A-forget-copy-read. Value 1.
//~ OUTCOME value 1
struct C: forget copy {}
fn main() -> Int {
    let c = C {};
    forget c;
    let d = c;
    forget d;
    1
}
