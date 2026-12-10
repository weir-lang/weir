// corpus.md §5.L.11 R-discard-forget-type ❌ R-Forget

// `discard` is the linear counterpart of `forget`: a `forget` value is forgotten.
//~ ERROR R-Forget @8
struct N: forget { x: Int }
fn main() -> Int {
    let n = N { x: 1 };
    discard n;
    0
}
//| fn main() -> Int {
//|     let n = N { x: 1 };
//|     discard n;
//|     0
//| }
