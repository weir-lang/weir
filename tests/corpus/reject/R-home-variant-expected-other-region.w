// corpus.md §5.D.1 R-home-variant-expected-other-region ❌ W-Type: a variant literal homed by its `let` annotation in `r` is a `Val[r]`, which cannot flow to a result in another region `s` (decision 10780)
// `y` shows the literal at `Val[s]` checks; `x`, at `Val[r]`, returned where `Val[s]` is declared, is W-Type, reported at the body it ends.
//~ ERROR W-Type @5
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
fn mix<r: region, s: region>[a: Alloc[r], b: Alloc[s]](k: Bool) -> Val[s] {
    let x: Val[r] = Num(1);
    let y: Val[s] = if k { Boxed(new[b] (2)) } else { Null };
    destroy y;
    if k { destroy x; Boxed(new[a] (3)) } else { x }
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let v = with s { mix[al, s.alloc](true) };
    destroy v;
    0
}
//| let x: Val[r] = Num(1); … if k { … } else { x }   // -> Val[s]
//~ UNCHECKED violation region-identity
