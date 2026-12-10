// corpus.md §5.K.4 R-extern-body-type ❌ W-Type Extern bodies (simulated foreign code) are still typed


//~ ERROR W-Type @5
extern "C" fn bad() -> Int { "s" }
fn main() -> Unit { () }
//| extern "C" fn bad() -> Int { "s" }
//| fn main() -> Unit { () }
