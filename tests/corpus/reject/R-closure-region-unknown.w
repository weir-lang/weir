// corpus.md §5.L.15 R-closure-region-unknown ❌ W-Name

// A closure's result type must name a region in scope; the body is not checked again against it.
//~ ERROR W-Name @6
fn main() -> Int {
    let g = |x: Int| -> Box[nowhere] Int { 1 };
    1
}
//| let g = |x: Int| -> Box[nowhere] Int { 1 };
