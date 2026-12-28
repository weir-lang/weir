// corpus.md §5.K R-handout-trait-op-answers-a-struct-that-borrows-its-argument ❌ R-HandOut: `make` declares that it answers with a value of the type parameter, and its clause answers with a struct that holds its argument's borrow
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
struct W: forget copy { m: &Int }
effect V<Self_> { tail op make(m: &Int) -> Self_ row {}; tail op get(s: &Self_) -> &Int row {}; }
handler VW for V<W> shared { tail make(m: &Int) { W { m: m } } tail get(s: &W) { s.m } }
canon V<W> = VW;
fn g<T: canon(V)>() -> Int {
    with v = canon V<T> {
        let t = { let x = 5; v.make(&x) };
        let y = 9;
        let q = v.get(&t);
        let r = *q;
        destroy t;
        r +% y
    }
}
fn main() -> Int { g<W>() }
