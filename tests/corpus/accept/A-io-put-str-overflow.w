// corpus.md §5.Z.1 A-io-put-str-overflow ✅ R-PanicSite
// `put_str` halts when the string does not fit: "hello" needs 5 bytes and the buffer holds 2.
//~ OUTCOME halt "put does not fit"
//~ TRACE fatal:put does not fit
fn main[p: Panic]() -> Int {
    let b: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut b), 0, "hello");
    1
}
