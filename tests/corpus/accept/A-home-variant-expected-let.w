// corpus.md §5.D.1 A-home-variant-expected-let ✅ R-Home clause 10: a variant literal none of whose payloads gives a home, unit (`Null`) or with a scalar payload (`Num(20)`), takes the home of the `let` annotation it initialises, also as an `if` branch under one (decision 10780)
// `build` is region-polymorphic, `r` fixed by its `Alloc[r]`, called at arena `s` and at `heap`; before decision 10780 each such literal was homed in the ambient `_`, W-Type against `Val[r]`. Value (1 + 20 + 7) + (1 + 20 + 3) = 52.
//~ OUTCOME value 52
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
fn score<r: region>(v: &Val[r]) -> Int {
    match &*v { Null => 1, Num(n) => *n, Boxed(b) => **b }
}
fn build<r: region>[a: Alloc[r]](t: Bool) -> Int {
    let x: Val[r] = Null;
    let y: Val[r] = Num(20);
    let z: Val[r] = if t { Boxed(new[a] (7)) } else { Num(3) };
    let n = score(&x) +% score(&y) +% score(&z);
    destroy x;
    destroy y;
    destroy z;
    n
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let m = with s { build[s.alloc](false) };
    build[al](true) +% m
}
//| let x: Val[r] = Null; let y: Val[r] = Num(20); let z: Val[r] = if t { Boxed(new[a] (7)) } else { Num(3) };
