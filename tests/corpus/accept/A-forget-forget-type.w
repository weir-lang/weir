// corpus.md §5.L.11 A-forget-forget-type ✅ As R-discard-forget-type with `forget`


//~ OUTCOME value 0
struct N: forget { x: Int }
fn main() -> Int {
    let n = N { x: 1 };
    forget n;
    0
}
//| fn main() -> Int {
//|     let n = N { x: 1 };
//|     forget n;
//|     0
//| }
