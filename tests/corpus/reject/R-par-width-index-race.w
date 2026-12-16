// corpus.md §5.R.7 R-par-width-index-race ❌ R-Par: branches of a `par` whose width is a handler field each set byte `i` of a buffer they share and read byte `i + 1`, which the next branch sets; unchecked, the data-race monitor catches the write beside the read
// Branch indexes are distinct, but what each one writes is shared storage all the branches reach (R-Par clause 5), whatever the width.
//~ ERROR R-Par @8
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads, p: Panic](n: usize) for E shared cross {
    tail get() { 0 }
    finally { let b: Array[8] u8 = array_repeat(0u8, 8); par[th] i in 0..self.n { byte_set[p](array_view_mut(&mut b), i, 1u8); let x = byte_at[p](array_view(&b), i +% 1usize); () } }
}
fn main[th: Threads, p: Panic]() -> Int { with c = C[th, p](2usize) { c.get() } }
