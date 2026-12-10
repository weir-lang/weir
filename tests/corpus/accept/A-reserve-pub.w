// corpus.md §5.W.29 A-reserve-pub ✅ R-UnusedCap clauses 5–6: a `pub fn` keeps a capability it does not use yet as `reserve`, and its callers supply it as for any other
// `fetch` will allocate in a later release; its interface already carries what a use of `Alloc` adds, so that release is `Same` for `weir interface --diff` (tests/cli.rs). Value 3.
//~ OUTCOME value 3
pub fn fetch[reserve al: Alloc](id: Int) -> Int { id }
fn main[al: Alloc]() -> Int { fetch[al](3) }
//| pub fn fetch(id: Int) -> Int with reserve Alloc {
//|     id
//| }
//| fn main() -> Int with Alloc {
//|     fetch(3)
//| }
