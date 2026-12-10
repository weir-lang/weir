// corpus.md §5.W.25 A-array-index-panics ✅ R-PanicSite: a `[p]` element built-in out of range performs `p.panic("index out of bounds")`; a `raise` handler answers it, and a guarded proved read beside it never panics (decision 4350)
// `array_get[c](&a, 5usize)` on three elements panics through `c`, whose clause answers 7; `array_get(&a, i)` under `i < 3usize` reads 3. Value 10.
//~ OUTCOME value 10
handler CatchPanic for Panic { raise panic(m: Str) { 7 } }
fn main() -> Int {
    let a = [1, 2, 3];
    let x = with c = CatchPanic { array_get[c](&a, 5usize) };
    let i = 2usize;
    let y = if i < 3usize { array_get(&a, i) } else { 0 };
    x +% y
}
