// corpus.md §5.W.14 A-int-panic-edges ✅ R-PanicSite
// `add[p]`, `sub[p]`, `mul[p]`, `div[p]` and `rem[p]` on two `Int`s panic at `i64`'s bounds, as on a fixed-width type: past either bound, and for `MIN / -1` and `MIN % -1`, `integer overflow`; a zero divisor of `rem`, `division by zero`; in range they give the value. Every operand is a local or a literal, so the interpreter's one-turn arithmetic runs each.
//~ OUTCOME value 9223372036854775805
//~ TRACE integer overflow, integer overflow, integer overflow, integer overflow, integer overflow, division by zero
handler Catch for Panic { raise panic(m: Str) { event(m); 0 } }
fn main[pn: Panic]() -> Int {
    let max = 9223372036854775807;
    let min = 0 -% max -% 1;
    let neg = 0 -% 1;
    let zero = 0;
    let a = with p = Catch { add[p](max, 1) };
    let b = with p = Catch { sub[p](min, 1) };
    let c = with p = Catch { mul[p](max, 2) };
    let d = with p = Catch { div[p](min, neg) };
    let e = with p = Catch { rem[p](min, neg) };
    let f = with p = Catch { rem[p](max, zero) };
    let g = add[pn](sub[pn](max, 1), rem[pn](min, max));
    a +% b +% c +% d +% e +% f +% g
}
