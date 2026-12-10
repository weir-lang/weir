// corpus.md §5.W.3 R-ensures-payload-binder ❌ W-Name: a guard's binder may name no parameter and not `result`, which the atom would then read instead of the payload
// The binder is a root of its atom's paths, beside the parameters (clause 1).
//~ ERROR W-Name @5
//~ ERROR W-Name @8
fn clash(b: usize) -> Option<usize> ensures Some(b) => b < 4 {
    None<usize>()
}
fn whole(b: usize) -> Option<usize> ensures Some(result) => result < b {
    None<usize>()
}
fn main() -> Unit { () }
