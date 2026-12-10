// corpus.md §5.K.203 R-const-destruct-struct ❌ W-Const: a `const` of a `destruct` struct whose fields are frozen is not frozen
// (kills `src/check/consts.rs:533:17: replace || with && in not_frozen`; decision 6254) `Voice` needs no drop glue (its one field is an `Int`), but it is `destruct`, not `forget`, and W-Const admits a struct only if it is `forget` and its fields are frozen: either failing makes the type not frozen.
//~ ERROR W-Const @5
struct Voice: destruct { pitch: Int }
const V: Voice = Voice { pitch: 440 };
fn main() -> Int { V.pitch }
