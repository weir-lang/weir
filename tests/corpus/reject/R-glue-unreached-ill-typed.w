// corpus.md §5.P.2 R-glue-unreached-ill-typed ❌ W-Type

// `struct G: destruct {} drop { ("drop:g") }`, `fn main() -> Int { 1 }`: glue no `destroy` reaches is checked once, and its value must be `()`. Before decision 125 it was checked only where a `destroy` reached it, and this was the §5.Q accept
// case A-glue-unreached-unchecked. Drop glue is checked once, reached or not (R-Bound): glue no `destroy` reaches must still have type `()`. Before decision 125 it was checked only where a `destroy` reached it (A-glue-unreached-unchecked).
//~ ERROR W-Type @6
struct G: destruct {} drop { ("drop:g") }
fn main() -> Int { 1 }
