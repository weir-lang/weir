// corpus.md §5.D.1 A-region-param-result-only-ambient ✅ R-Home clause 6: a region parameter only the result names, at a call with no expected type, is the caller's ambient region (`heap` in `main`), also through another call's parameter, a region parameter's or `_`, and out of an arena's `with`, where it holds nothing (decision 10800)
// Before decision 10800 `a` was typed `Val[r]`, the callee's own spelling, so `destroy a` was R-DropRow (no `Free` serving `r`) and `p` W-Type (`expected heap, found r`). `v` is made under `with s` but lives in `heap`, so it outlives `s`. Value 1 + 1 = 2.
//~ OUTCOME value 2
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
fn score<r: region>(v: &Val[r]) -> Int {
    match &*v { Null => 1, Num(n) => *n, Boxed(b) => **b }
}
fn nul<r: region>() -> Val[r] { Null }
fn none<r: region>() -> Option<Box[r] Int> { None<Box[r] Int>() }
fn pass<r: region>(o: Option<Box[r] Int>) -> Option<Box[r] Int> { o }
fn keep(o: Option<Box[_] Int>) -> Option<Box[_] Int> { o }
fn main[al: Alloc]() -> Int {
    let a = nul();
    let p: Option<Box[heap] Int> = none();
    let o = pass(none());
    let e = keep(none());
    let s = arena[al]();
    let v = with s { nul() };
    destroy s;
    let i = match p { Some(b) => { let z = *b; destroy b; z }, None => 0 };
    let j = match o { Some(b) => { let z = *b; destroy b; z }, None => 0 };
    let l = match e { Some(b) => { let z = *b; destroy b; z }, None => 0 };
    let n = score(&a) +% score(&v) +% i +% j +% l;
    destroy a;
    destroy v;
    n
}
//| let a = nul(); let p: Option<Box<Int>> = none(); let o = pass(none()); let v = with s { nul() };
