// corpus.md §5.K.42 R-byte-race-slice-put-str-bytes ❌ R-Par: one branch `put_bytes` into byte 3 of a buffer the branches share while the other `put_str`s into it through a `slice_mut` at offset 2; unchecked, the byte race is caught
// (kills `src/interp/bytes.rs:224:42: replace + with * in M<'a, 'p, 't>::bytes_op` (`put_str`), `src/interp/bytes.rs:239:42: replace + with * in M<'a, 'p, 't>::bytes_op` (`put_bytes`)) Decision 553 tracks each byte a built-in touches: `put_bytes` writes byte 3 of `b` directly and `put_str` reaches byte 3 as index 1 of a view at offset 2. The mutants record `off * i` (byte 0 and byte 2), so the two strands touch different bytes and the race goes unreported.
//~ ERROR R-Par @12
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads, p: Panic] for E shared cross {
    tail get() { 0 }
    finally {
        let b: Array[8] u8 = array_repeat(0u8, 8);
        let src: Array[1] u8 = array_repeat(0u8, 1);
        par[th] i in 0..2 {
            if i == 0 { let e = put_bytes[p](array_view_mut(&mut b), 3, array_view(&src)); () } else { let e = put_str[p](slice_mut[p](array_view_mut(&mut b), 2, 6), 1, "x"); () }
        }
    }
}
fn main[th: Threads, p: Panic]() -> Int { with c = C[th, p] { c.get() } }
