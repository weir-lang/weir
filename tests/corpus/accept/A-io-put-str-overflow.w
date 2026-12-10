// corpus.md §5.Z.1 A-io-put-str-overflow ✅ R-PanicSite
// `put_str` halts when the string does not fit: "hello" needs 5 bytes and the buffer holds 2.
//~ OUTCOME halt "put does not fit"
//~ TRACE fatal:put does not fit
fn main[p: Panic]() -> Int {
    let b: Bytes[2] = bytes_new(2);
    put_str[p](&mut b, 0, "hello");
    1
}
