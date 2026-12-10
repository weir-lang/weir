// corpus.md §5.D.1 A-home-variant-expected-arg ✅ R-Home clause 10: a variant literal with no home-giving payload takes its home from a call's parameter, once a capability or an earlier argument fixed its region, from a homed struct's field, and from a homed enum's payload, nested (`Two(Num(2), Boxed(..))`, `One(Null)`) or an `Option`'s (decision 10780)
// All in `run`'s region `r`, an arena. `keep`'s `s` is fixed by its capability alone; `held`'s parameter names `heap`, whatever the caller's `_`. Value (1 + 30) + 1 + 4 + (2 + 8) + 1 + 9 + (4 + 1) + 6 = 67.
//~ OUTCOME value 67
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
enum Wrap: destruct { One(Val), Two(Val, Val) }
struct Pair: destruct { key: Val, val: Val }
fn score<r: region>(v: &Val[r]) -> Int {
    match &*v { Null => 1, Num(n) => *n, Boxed(b) => **b }
}
fn take<r: region>[f: Free[r]](v: Val[r], w: Val[r]) -> Int {
    let n = score(&v) +% score(&w);
    destroy v;
    destroy w;
    n
}
fn keep<s: region>[a: Alloc[s]](v: Val[s]) -> Int {
    let b = new[a] (1);
    let n = match &v { Num(n) => *n +% *b, Null => *b, Boxed(x) => **x };
    destroy b;
    destroy v;
    n
}
fn held[f: Free[heap]](v: Val[heap]) -> Int {
    let n = score(&v);
    destroy v;
    n
}
fn run<r: region>[a: Alloc[r], h: Alloc[heap]]() -> Int {
    let n = take[a](Null, Num(30));
    let p: Pair[r] = Pair { key: Null, val: Num(4) };
    let w: Wrap[r] = Two(Num(2), Boxed(new[a] (8)));
    let o: Wrap[r] = One(Null);
    let s: Option<Val[r]> = Some<Val[r]>(Num(9));
    let m = n +% score(&p.key) +% score(&p.val);
    let k = match &w { Two(x, y) => score(x) +% score(y), One(x) => score(x) };
    let j = match &o { One(x) => score(x), Two(_, _) => 0 };
    let i = match &s { Some(x) => score(x), None => 0 };
    destroy p;
    destroy w;
    destroy o;
    destroy s;
    m +% k +% j +% i +% keep[a](Num(4)) +% held[h](Num(6))
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    with s { run[s.alloc, al]() }
}
//| let n = take[a](Null, Num(30)); let p: Pair[r] = Pair { key: Null, val: Num(4) }; let w: Wrap[r] = Two(Num(2), Boxed(new[a] (8)));
