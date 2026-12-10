// corpus.md §5.K.29 A-init-join-same-field ✅ R-Init: both paths initialise the same field
// Each path sets only `a`, so the paths agree and the join keeps `{a}`; `s.b` then completes `s` (block.rs `join_uninit`, `x == y`).
//~ OUTCOME value 4
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    if coin() { s.a = 1; } else { s.a = 1; };
    s.b = 3;
    s.a +% s.b
}
