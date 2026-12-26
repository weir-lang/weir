// corpus.md §5.K.208 R-field-loop-over-what-has-no-variants ❌ W-FieldLoop: `comptime match` on an `Int`, which is no enum: the binder `v` has no type, and what the loop over its fields does is told nothing
// Found by breaking the self-hosted check: with a mutant of `is_reflected` (reflect.weir) it told otherwise, and no other case showed it.
//~ ERROR W-FieldLoop @7
//~ UNCHECKED ill-formed
fn main() -> Int {
    let n = 0;
    comptime match &n { [v] => comptime for f in v.fields() { x.b = 9; }, };
    0
}
