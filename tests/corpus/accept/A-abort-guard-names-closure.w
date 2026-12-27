// corpus.md §5.K.207 A-abort-guard-names-closure ✅ a guard's code binds a closure to another name and calls it
// A walk of the guard on trial leaves no name behind (decision 16634).
//~ OUTCOME value 0
fn f(a: u32) -> u32 { a }
fn main() -> u32 {
    let g = || -> Unit { };
    { f(0u32) } on_abort { let z = g; g() }
}
