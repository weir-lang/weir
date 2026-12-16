// corpus.md §5.Z.2 R-bytes-copy-struct-moves ❌ W-Move: a struct that does not declare `copy` moves though its only field is a `Array[n] u8`: the second by-value use of `w` is refused (decision 4865)
// `W` holds a `copy` field and is not `copy` itself, as any struct that does not say so (R-Kinds); A-bytes-copy-struct-field declares it. Unchecked, the second `take(w)` reads the moved-out local.
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct W: forget { b: Array[4] u8 }
fn take(w: W) -> Int { 0 }
fn main() -> Int {
    let w = W { b: array_repeat(0u8, 4) };
    let x = take(w);
    let y = take(w);
    x +% y
}
