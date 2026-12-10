// corpus.md §5.Y R-hole-untyped ❌ W-Hole, W-Type
//
// An untyped hole types as anything, like a reported error: `x` is used as a `Str` and as the `Int` result with no W-Type there, and the hole does not end the path, so the unrelated mismatch at `b` is still reported. Unchecked, the run reaches the hole (ill-formed).
//~ ERROR W-Hole @8
//~ ERROR W-Type @10
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x = ?any;
    let s: Str = x;
    let b: Bool = 1;
    x
}
//| fn main() -> Int { let x = ?any; let b: Bool = 1; x }
