// corpus.md §5.L.12 R-op-dup-param ❌ W-Name

// An op declares parameter `x` twice, even unused.
//~ ERROR W-Name @5
effect E { tail op e(x: Int, x: Int) -> Int; }
fn main() -> Int { 0 }
//| effect E { tail op e(x: Int, x: Int) -> Int; }
//| fn main() -> Int { 0 }
