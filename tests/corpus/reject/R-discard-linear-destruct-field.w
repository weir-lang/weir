// corpus.md §5.O.3 R-discard-linear-destruct-field ❌ R-Linear

// `discard` runs nothing: a linear value that owns, through its fields transitively, a value with drop glue, a `Box` or a tracked owner would abandon it (`Index::discard_abandons`). `discard l` with `l: L { d: D }`, `D` destruct (§8.3, §8.4). Explicit-drop monitor (`discarded` looks into a linear value's fields).
//~ ERROR R-Linear @10
//~ UNCHECKED violation explicit-drop
struct D: destruct { x: Int } drop { event("D dropped") }
struct L: linear { d: D }
fn main() -> Int {
    let l = L { d: D { x: 1 } };
    discard l;
    1
}
