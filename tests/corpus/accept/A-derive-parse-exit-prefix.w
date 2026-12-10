// corpus.md §5.W.17 A-derive-parse-exit-prefix ✅ W-FieldLoop, W-Exit: a `return` out of a reflected literal's field destroys the fields it evaluated

// An `Option`-returning derived `Parse`: the second field's expression is `match … { None => return None<T>, Some(x) => x }`. No exit targets the literal (W-FieldLoop clause 3), so the `return` leaves it with `Seg`'s `Res` evaluated, which the literal destroys (trace `drop`, clause 5); the evaluated fields are not pending values the exit abandons (W-Exit clause 4). Value 0.
// --- shared setup ---
effect Parse<Self_> { tail op parse(n: usize) -> Option<Self_>; }
handler ParseInt for Parse<Int> {
    tail parse(n: usize) { if n == 1usize { None<Int> } else { Some<Int>(5) } }
}
canon Parse<Int> = ParseInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler ParseRes for Parse<Res> { tail parse(n: usize) { Some<Res>(Res { n: 1 }) } }
canon Parse<Res> = ParseRes;
handler DeriveParse<T: reflect(Parse)> for Parse<T> {
    tail parse(n: usize) {
        comptime for v in variants<T>() {
            if v.index == n {
                return Some<T>([v] {
                    [f]: match with h = canon Parse<f> { h.parse(n) } {
                        None => return None<T>,
                        Some(x) => x,
                    }
                })
            } else { () }
        };
        None<T>
    }
}
enum Shape: destruct { Dot, Seg(Res, Int) }
canon Parse<Shape> = DeriveParse<Shape>;
// --- case ---
//~ OUTCOME value 0
//~ TRACE drop
fn main() -> Int {
    let s = with h = canon Parse<Shape> { h.parse(1usize) };
    match s {
        None => 0,
        Some(sh) => match sh { Dot => 1, Seg(r, k) => { destroy r; k } },
    }
}
//| trait Parse { fn parse(n: usize) -> Option<Self>; }
//| impl DeriveParse<T: reflect(Parse)> Parse for T {
//|     fn parse(n: usize) -> Option<T> {
//|         comptime for v in variants::<T>() {
//|             if v.index == n { return Some([v] { [f]: match f::parse(n) { None => return None, Some(x) => x } }) }
//|         }
//|         None
//|     }
//| }
