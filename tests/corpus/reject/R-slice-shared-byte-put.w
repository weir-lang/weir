// corpus.md §5.K.33 R-slice-shared-byte-put ❌ W-Type: `slice` of a `&mut Slice u8` is a shared view, so `byte_put` through it is refused; run unchecked, the interpreter refuses the write
// (kills `bytes_op`'s `write` deletion: a `slice` keeping its argument's `&mut` access lets the unchecked write land)
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice[p](array_view(&b), 0, 2);
    let ok = byte_put(s, 0, 7u8);
    if ok { 1 } else { 0 }
}
