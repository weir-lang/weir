// corpus.md §5.W.16 A-const-borrow-static ✅ W-Const clause 7: `&C` of a `const` borrows the one copy the program keeps, so it leaves a function, a `match` arm, a loop and a block, and is stored where a `'static` borrow would be (decision 16000)
// `pick` returns the view of `TABLE` or of `ONE`'s field, `row` an element's borrow, `held` a borrow bound in a block that ended; `Keep` holds one past every scope that took it, and a second borrow of one `const` reads the same storage. Value: 2 + 4 (lengths) + 2 (row 1) + 7 (`ONE.n`) + 7 (through `Keep`) + 5 (the scalar) = 27.
// --- shared setup ---
struct Row: forget copy { n: Int, s: Str }
struct One: forget copy { n: Int, xs: Array[4] u8 }
struct Keep: forget copy { r: &One }
// --- case ---
//~ OUTCOME value 27
const TABLE: Array[2] Row = [Row { n: 1, s: "a" }, Row { n: 2, s: "b" }];
const ONE: One = One { n: 7, xs: [1u8, 2u8, 3u8, 4u8] };
const FIVE: Int = 5;
fn pick(first: Bool) -> &Slice Row {
    if first { array_view(&TABLE) } else { let t = &TABLE; array_view(&*t) }
}
fn bytes() -> &Slice u8 { let o = &ONE; array_view(&(*o).xs) }
fn row(i: usize) -> &Row requires i < 2 { array_ref(&TABLE, i) }
fn held() -> &One { let k = { let inner = &ONE; Keep { r: inner } }; k.r }
fn scalar() -> &Int { loop { break &FIVE } }
fn main() -> Int {
    let k = Keep { r: held() };
    let p = pick(true);
    let b = bytes();
    let r = row(1usize);
    let h = held();
    let s = scalar();
    wrap<usize, Int>(p.len) +% wrap<usize, Int>(b.len) +% (*r).n +% (*h).n +% (*k.r).n +% *s
}
