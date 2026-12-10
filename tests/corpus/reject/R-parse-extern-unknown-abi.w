// corpus.md §5.M.4 R-parse-extern-unknown-abi ❌ PARSE (W-Name)

// An extern ABI is `"C"` or `"C-unwind"` (R-FFI-Unwind decides by it).
//~ PARSE @5
extern "Rust" fn e(n: Int) -> Int { n }
fn main() -> Unit { () }
