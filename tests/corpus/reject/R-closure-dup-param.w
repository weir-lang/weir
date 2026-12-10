// corpus.md §5.L.12 R-closure-dup-param ❌ W-Name

// A closure declares parameter `x` twice.
//~ ERROR W-Name @6
fn main() -> Int {
    let f = |x: Int, x: Int| -> Int { x };
    f(1, 2)
}
//| fn main() -> Int {
//|     let f = |x: Int, x: Int| -> Int { x };
//|     f(1, 2)
//| }
