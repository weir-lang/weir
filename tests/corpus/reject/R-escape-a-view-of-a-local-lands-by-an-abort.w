// corpus.md §5.K.208 R-escape-a-view-of-a-local-lands-by-an-abort ❌ R-Escape, R-Conform: `r` views `b` when `c.boom` leaves the block that `b` lives in; the store that would put it back comes after. `Catch` lacks its clause, told on its own (R-Conform)
// Found by breaking the self-hosted check: with a mutant of `lands` (origin.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @7
//~ ERROR R-Escape @13
//~ UNCHECKED ill-formed
effect Ex { raise op boom() -> !; }
handler Catch for Ex {}
fn main[p: Panic]() -> Int {
    let o: Array[4] u8 = array_repeat(0u8, 4);
    let r = slice(array_view(&o), 0, 2);
    let n = with c = Catch {
        let b: Array[4] u8 = array_repeat(0u8, 4);
        r = slice(array_view(&b), 0, 2);
        if coin() { c.boom() } else {};
        r = slice(array_view(&o), 0, 2);
        0
    };
    n +% from<u8, Int>(byte_at[p](r, 0))
}
