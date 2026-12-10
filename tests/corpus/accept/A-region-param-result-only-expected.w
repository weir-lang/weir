// corpus.md §5.D.1 A-region-param-result-only-expected ✅ R-Home clauses 6 and 8: a region parameter only the result names (`nul<r>() -> Val[r]`) is fixed by the region the call's expected type has there: a `let` annotation, the caller's result, a homed parameter or an `Option` one a capability fixed, a homed payload, an `Option`'s type argument and a closure's parameter (decision 10800)
// All in `run`'s region `q`, an arena, but `hp`'s, which names `heap`, whatever the caller's `_`. Before decision 10800 each result was typed in the callee's own spelling `r`, W-Type against `Val[q]`; the closure's argument `c(nul())` was typed in the unit's ambient region until the stream's hunt found it. Value 1 + 7 + (1 + 2) + (1 + 3) + 10 + 20 + 30 + 1 = 76.
//~ OUTCOME value 76
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
enum Wrap: destruct { One(Val), Two(Val, Val) }
fn score<r: region>(v: &Val[r]) -> Int {
    match &*v { Null => 1, Num(n) => *n, Boxed(b) => **b }
}
fn nul<r: region>() -> Val[r] { Null }
fn num<r: region>(n: Int) -> Val[r] { Num(n) }
fn none<r: region>() -> Option<Box[r] Int> { None<Box[r] Int>() }
fn take<r: region>[f: Free[r]](v: Val[r], w: Val[r]) -> Int {
    let n = score(&v) +% score(&w);
    destroy v;
    destroy w;
    n
}
fn opt<r: region>[f: Free[r]](o: Option<Box[r] Int>) -> Int {
    match o { Some(b) => { let z = *b; destroy b; z }, None => 20 }
}
fn hp(o: Option<Box[heap] Int>) -> Option<Box[heap] Int> { o }
fn mk<q: region>[f: Free[q]](b: Box[q] Int) -> Val[q] {
    let k = *b;
    destroy b;
    num(k)
}
fn run<q: region>[a: Alloc[q], h: Free[heap]]() -> Int {
    let x: Val[q] = nul();
    let y = mk[a](new[a] (7));
    let n = take[a](nul(), num(2));
    let w: Wrap[q] = Two(nul(), Boxed(new[a] (3)));
    let o: Option<Box[q] Int> = none();
    let k = match &w { Two(u, v) => score(u) +% score(v), One(u) => score(u) };
    let j = match o { Some(b) => { let z = *b; destroy b; z }, None => 10 };
    let i = opt[a](none());
    let g = match hp(none()) { Some(b) => { let z = *b; destroy[h] b; z }, None => 30 };
    let c = |v: Val[q]| -> Val[q] { v };
    let u = c(nul());
    let m = score(&x) +% score(&y) +% n +% k +% j +% i +% g +% score(&u);
    destroy x;
    destroy y;
    destroy w;
    destroy u;
    m
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    with s { run[s.alloc, al]() }
}
//| let x: Val in q = nul(); let y: Val in q = mk(Box::new(7)); let w: Wrap in q = Wrap::Two(nul(), Val::Boxed(Box::new(3)));
