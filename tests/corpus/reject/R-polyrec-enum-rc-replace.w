// corpus.md §5.V R-polyrec-enum-rc-replace ❌ W-Type: a `replace` of an expansive enum is judged in a bounded walk; the program is refused for its expansive cycle alone (decision 15309)
//~ ERROR W-Type @5
// Decision 15309: R-Store's walk for the handles a callee handed `L<T>` may store into (then `written_cells`, now `holder_positions`) keyed the handles it passed by their whole type, and behind each `Rc` sits `L` at a larger argument, so the walk never ended (the mutation pass's timeouts on R-polyrec-enum-rc). Keyed by declaration where a use is expansive, it ends.
// --- shared setup ---
enum L<T: forget>: destruct { Nil, Cons(T, Rc[heap] L<Option<T>>) }
fn exchange<T: forget copy>(l: &mut L<T>, m: L<T>) -> L<T> { replace(l, m) }
fn main() -> Int { 0 }
