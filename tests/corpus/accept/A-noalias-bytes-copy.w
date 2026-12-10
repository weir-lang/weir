// corpus.md §5.S.6 A-noalias-bytes-copy ✅ value 7: a marked `&mut Bytes` written by `copy_bytes` from a second buffer, then read through it (decision 7977)
// `copy_bytes` walks both operands before it reads `s` and writes `a`, so each access takes its own operand's tag (`na_span_via`, `na_span_use`), not the last walk's: the write of `k`'s byte 0 goes through `a`, as the `byte_set` before it and the read after it do, and `t` is only read. `noalias` stays quiet. Kills `na_span_use -> ()`, which would count the write through `s`'s tag and fire (decision 7977).
fn g[p: Panic](a: &mut Bytes, s: &Bytes) -> Int {
    byte_set[p](a, 0usize, 1u8);
    copy_bytes[p](a, s);
    from<u8, Int>(byte_at[p](a, 0usize))
}
fn main[p: Panic]() -> Int {
    let k: Bytes[4] = bytes_new(4);
    let t: Bytes[4] = bytes_new(4);
    byte_set[p](&mut t, 0usize, 7u8);
    g[p](&mut k, &t)
}
