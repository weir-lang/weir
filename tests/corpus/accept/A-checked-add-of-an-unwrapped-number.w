// corpus.md §5.W.25 A-checked-add-of-an-unwrapped-number ✅ W-Type: `unwrap<u8>` is a `u8`, so `checked_add` of two such answers an `Option<u8>`, `None` past 255. Value 1.
//~ OUTCOME value 1
fn main[p: Panic]() -> Int {
    let a = unwrap<u8>[p](Some<u8>(200u8));
    match checked_add(a, a) { Some(_) => 0, None => 1 }
}
