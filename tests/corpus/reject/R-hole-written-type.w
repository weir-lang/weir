// corpus.md §5.Y R-hole-written-type ❌ W-Hole, W-Name
//
// A hole's written type is checked like a `let` annotation's: `?a: Nope` names no type and `?b: Box[q] Int` names no region, each reported beside the hole, and such a hole types as anything. Unchecked, the run reaches the first hole (ill-formed).
//~ ERROR W-Hole @10
//~ ERROR W-Name @10
//~ ERROR W-Hole @11
//~ ERROR W-Name @11
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x = ?a: Nope;
    let y = ?b: Box[q] Int;
    0
}
