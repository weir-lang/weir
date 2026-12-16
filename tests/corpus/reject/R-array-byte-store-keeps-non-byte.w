// corpus.md §5.W.25 R-array-byte-store-keeps-non-byte ❌ W-Type, R-EntryFact: an `Int` stored into an `Array[2] u8`, and the element read back used as an index
// `n` is an `Int`, not a `u8`, and a `u8` is no `usize` (W-Type); the element read gives no fact for the proved `array_get` (R-EntryFact). Unchecked, the byte array holds the stored `300` as itself, not truncated to a byte (`Obj::set_elem`), so the index is past `big`'s 100 elements and the proved read fires the fact monitor; truncated to 44 it would read `value 7`.
//~ ERROR W-Type @10
//~ ERROR W-Type @12
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
fn main() -> Int {
    let a = [1u8, 2u8];
    let n = 300;
    let o = array_replace(&mut a, 0usize, n);
    let big = array_repeat(7, 100);
    array_get(&big, array_get(&a, 0usize))
}
