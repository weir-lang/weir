// corpus.md §5.L.12 R-fn-dup-param ❌ W-Name

// A function declares parameter `x` twice.
//~ ERROR W-Name @5
fn f(x: Int, x: Bool) -> Int { 0 }
fn main() -> Int { f(1, true) }
//| fn f(x: Int, x: Bool) -> Int { 0 }
//| fn main() -> Int { f(1, true) }
