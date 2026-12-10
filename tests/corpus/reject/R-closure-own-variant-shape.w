// corpus.md §5.K.30 R-closure-own-variant-shape ❌ R-Escape, R-ShapeStable: a closure returns a payload borrow of its own enum parameter
// The variant of the closure's first own local is the shape its result reaches: kills src/check/calls.rs:868 `<` → `<=` (the tied filter) and src/check/calls.rs:1016 `<` → `<=` (index panic in shape_of).
//~ ERROR R-Escape @8
//~ ERROR R-ShapeStable @8
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let k = 0;
    let f = |o: Opt| -> &Int { match &o { Full(p) => p, Empty => &k } };
    let r = f(Full(4));
    *r
}
