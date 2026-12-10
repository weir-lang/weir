// corpus.md §5.D.1 A-home-variant-expected-result ✅ R-Home clause 10: a variant literal with no home-giving payload takes the declared result's home at a function's tail, at a `return`, and as a `match` arm or `if` branch in result position (decision 10780)
// `tail` returns `Null` after a `destroy`, `early` returns `Num(7)` early, `arms` returns `Null` or `Num(i)` from arms beside a boxed one. Value 1 + 7 + 100 + 1 + 1 + 5 + 9 = 124.
//~ OUTCOME value 124
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
enum Kind: forget copy { N, I(Int), T }
fn score<r: region>(v: &Val[r]) -> Int {
    match &*v { Null => 1, Num(n) => *n, Boxed(b) => **b }
}
fn tail<r: region>[f: Free[r]](b: Box[r] Int) -> Val[r] {
    destroy b;
    Null
}
fn early<r: region>[a: Alloc[r]](k: Bool) -> Val[r] {
    if k { return Num(7) } else { () };
    Boxed(new[a] (100))
}
fn arms<r: region>[a: Alloc[r]](k: Kind) -> Val[r] {
    match k { N => Null, I(i) => if i == 0 { Null } else { Num(i) }, T => Boxed(new[a] (9)) }
}
fn main[al: Alloc]() -> Int {
    let vs = [tail[al](new[al] (0)), early[al](true), early[al](false), arms[al](N), arms[al](I(0)), arms[al](I(5)), arms[al](T)];
    let n = 0;
    for i in 0usize..7usize { n = n +% score(array_ref(&vs, i)) };
    destroy vs;
    n
}
//| fn early<r: region>[a: Alloc[r]](k: Bool) -> Val[r] { if k { return Num(7) } else { () }; Boxed(new[a] (100)) }
