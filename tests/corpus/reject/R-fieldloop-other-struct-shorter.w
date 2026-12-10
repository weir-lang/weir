// corpus.md §5.K.34 R-fieldloop-other-struct-shorter ❌ W-FieldLoop: `q.[f]` for a field `f` of `P` on a `Q` with fewer fields; unchecked, `Q` has no field 1
// `f` is a field of `P`, not of `Q` (W-FieldLoop clause 4). Unchecked, the second iteration names field 1 of a one-field `Q`, which is ill-formed. (kills `src/interp/place.rs:331:35: replace match guard i < s.fields.len() with true in M<'a, 'p, 't>::refl_step` and `src/interp/place.rs:331:37: replace < with <= …`: an index out of bounds)
//~ ERROR W-FieldLoop @9
//~ UNCHECKED ill-formed
struct P: forget copy { a: Int, b: Int }
struct Q: forget copy { a: Int }
fn main() -> Int {
    let q = Q { a: 1 };
    comptime for f in fields<P>() { let r = &q.[f]; () };
    0
}
