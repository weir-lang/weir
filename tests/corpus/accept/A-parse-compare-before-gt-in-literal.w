// corpus.md §5.M.5 A-parse-compare-before-gt-in-literal ✅ `a < 7, f1: b > c` inside a struct literal is two comparisons: a `<` reads as type arguments only when its candidate list closes before any `)` or `]` opened before it and holds no literal outside `[…]`, so `(x < 7)` and `x < 7,` both end it (decision 3891)
// Both fields read as comparisons: `R { f0: true, f1: false }`, value 1.
//~ OUTCOME value 1
struct R: forget copy { f0: Bool, f1: Bool }
fn main() -> Int {
    let x = 3;
    let y = 1;
    let r = R { f0: (x < 7), f1: (y > { 2 }) };
    let s = R { f0: x < 7, f1: y > { 2 } };
    if r.f0 { if r.f1 { 0 } else { if s.f0 { if s.f1 { 0 } else { 1 } } else { 0 } } } else { 0 }
}
