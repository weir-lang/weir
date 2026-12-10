// corpus.md §5.E R-name-retire-from-removed ❌ W-Name: `with r = retire_from(b, leak) { … }` is no built-in `with` form: it names a handler no program declares
// `retire_from` and the policy names are ordinary names now; the `with` reports the unknown handler. Static only.
//~ ERROR W-Name @4
fn main() -> Int { let b = 1; with r = retire_from(&mut b, leak) { () }; 1 }
