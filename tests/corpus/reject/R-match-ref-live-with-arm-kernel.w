// corpus.md §5.K.68 R-match-ref-live-with-arm-kernel ❌ W-Type: a `match &x` whose arms are `*a`, an `&Int`, and a `with` of a `fallible` handler whose body is `5`: the arm's path is live, so it has the `with`'s type `Int`, which `&Int` does not admit
// The neighbour of A-match-ref-dead-with-arm-kernel: with the `with`'s body live, the arm keeps its expression's type (W-Type clause 11) in weir and the model alike. Static only.
//~ ERROR W-Type @12
effect E { fallible op o(p: &Int) -> Int; }
enum N: forget { V0(&Int), V1(&Int) }
handler H for E {
    fallible o(p: &Int) { abort(*p) }
}
fn main() -> Int {
    let x = 1;
    let n = V0(&x);
    let y = match &n { V0(a) => { *a }, V1(b) => with h = H { 5 } };
    0
}
