// corpus.md §5.K.42 R-byte-race-slice-get-put ❌ R-Par: one branch `byte_put`s byte 3 of a buffer the branches share while the other reads it through `byte_get` on a `slice` at offset 2; unchecked, the byte race is caught
// (kills `src/interp/bytes.rs:163:46: replace + with * in M<'a, 'p, 't>::bytes_op` (`byte_get`), `src/interp/bytes.rs:177:46: replace + with * in M<'a, 'p, 't>::bytes_op` (`byte_put`)) Decision 553 tracks each byte a built-in touches: `byte_put` writes byte 3 of `b` directly and `byte_get` reaches byte 3 as index 1 of a view at offset 2. The mutants record `off * i` (byte 0 and byte 2), so the two strands touch different bytes and the race goes unreported.
//~ ERROR R-Par @11
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads, p: Panic] for E shared cross {
    tail get() { 0 }
    finally {
        let b: Array[8] u8 = array_repeat(0u8, 8);
        par[th] i in 0..2 {
            if i == 0 { let ok = byte_put(array_view_mut(&mut b), 3, 1u8); () } else { let x = byte_get(slice[p](array_view(&b), 2, 6), 1); () }
        }
    }
}
fn main[th: Threads, p: Panic]() -> Int { with c = C[th, p] { c.get() } }
