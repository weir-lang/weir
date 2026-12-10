// corpus.md §5.W.3 R-ensures-payload-variant ❌ W-Type: a guard names a variant of the result's enum holding one payload, and its atom names the payload by the binder; `None` holds none, `Nope` is no variant of `Option<usize>`, and `result` under a guard is the whole `Option`
// The guard's binder stands for that one payload, so a variant of no payload, or of another type, leaves it nothing to name, and `result` names no integer.
//~ ERROR W-Type @6
//~ ERROR W-Type @9
//~ ERROR W-Type @12
fn none(b: usize) -> Option<usize> ensures None(i) => i < b {
    None<usize>()
}
fn nope(b: usize) -> Option<usize> ensures Nope(i) => i < b {
    None<usize>()
}
fn whole(b: usize) -> Option<usize> ensures Some(i) => i < result {
    None<usize>()
}
fn main() -> Unit { () }
