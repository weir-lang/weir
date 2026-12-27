// corpus.md §5.K.60 A-owner-param-released-at-return ✅ R-Owner clause 10: a `return` releases the owners the parameters still hold at the `return`: a function's, a clause's and a closure's
// The control-conformance oracle reads each release at its `return`; the unit's end judges the same releases, at another point (decision 721).
//~ OUTCOME value 7
effect Take { tail op put(a: Arena, n: Int) -> Int; }
handler H() for Take {
    tail put(a: Arena, n: Int) { if n == 0 { return 1 } else { () }; n }
}
fn held(a: Arena, n: Int) -> Int { if n == 0 { return 2 } else { () }; n }
fn main[al: Alloc]() -> Int {
    let c = |a: Arena, n: Int| -> Int { if n == 0 { return 4 } else { () }; n };
    let h = with t = H() { t.put(arena[al](), 0) };
    held(arena[al](), 0) +% h +% c(arena[al](), 0)
}
