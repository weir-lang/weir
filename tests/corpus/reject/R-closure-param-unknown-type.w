// corpus.md §5.L.15 R-closure-param-unknown-type ❌ W-Name

// A closure's parameter type must name a declared type.
//~ ERROR W-Name @6
fn main() -> Int {
    let f = |x: Foo| -> Int { 1 };
    1
}
//| let f = |x: Foo| -> Int { 1 };
