// corpus.md §5.K.68 A-match-ref-dead-with-arm-kernel ✅ W-Type: a `match &x` whose arms are `*a`, an `&Int`, and a `with` of a `fallible` handler whose body throws: the arm's path is dead at its end, so it has type `!`, not the clause's `Int`
// A `match` arm whose path is dead at its end has type `!` (W-Type clause 11, `leave_block`), whatever its expression's type: the `with` is typed by its `abort` clause, but its body's path, which the `with` continues, is dead. The model joined the expression's type, `Int`, with the other arm's `&Int` and reported W-Type, where weir accepts; a plain `match x` hid it, its first arm being an `Int` (found by `model-frag-diff`, seeds 1026 and 11477, decision 3700).
//~ OUTCOME value 0
effect E { fallible op o(p: &Int) -> Int; }
enum N: forget { V0(&Int), V1(&Int) }
handler H for E {
    fallible o(p: &Int) { abort(*p) }
}
fn main[t: Throw]() -> Int {
    let x = 1;
    let n = V0(&x);
    let y = match &n { V0(a) => { *a }, V1(b) => with h = H { t.throw("m") } };
    0
}
