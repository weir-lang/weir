// corpus.md §5.K.68 R-region-call-result-owner-moved-kernel ❌ R-Escape: a call's result that can hold a borrow depends on the owners of the regions its arguments live in, here `o`, moved before `b` is destroyed
// What a call's arguments hand besides their origins is the owners of their regions (`cross_args`), which a result that can hold a borrow gains (decision 3567; `model-frag-diff` seed 10535). `b` direct from `new` would follow the owner to `o2`.
//~ ERROR R-Escape @11
enum N: forget copy { V0, V1(&Int) }
fn pass(a: Box[_] N) -> Box[_] N { a }
fn main[rt4: Alloc]() -> Int {
    let x = 3;
    let o: Arena = arena[rt4]();
    let b = with o { pass(new[o.alloc] V1(&x)) };
    let o2 = o;
    destroy[o2.free] b;
    0
}
