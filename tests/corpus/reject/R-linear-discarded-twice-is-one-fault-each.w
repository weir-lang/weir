// corpus.md §5.K.208 R-linear-discarded-twice-is-one-fault-each ❌ R-Linear, W-Move: `discard l` would leave out the drop of the field `d`; the second `discard` is of a moved value, and is told of that alone
// Found by breaking the self-hosted check: with a mutant of `ended` (call.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Linear @10
//~ ERROR W-Move @11
//~ UNCHECKED violation explicit-drop
struct D: destruct { x: Int } drop {}
struct L: linear { d: D }
fn main() -> Int {
    let l = L { d: D { x: 1 } };
    discard l;
    discard l;
    0
}
