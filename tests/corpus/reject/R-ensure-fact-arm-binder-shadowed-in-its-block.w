// corpus.md §5.W.3 R-ensure-fact-arm-binder-shadowed-in-its-block ❌ R-EnsureFact: the arm of `Some(x)` answers another `x`, declared before its value, of which the fact of `g` says nothing
//~ ERROR R-EnsureFact @21
//~ UNCHECKED violation fact
struct V: forget copy { len: usize }
struct S: forget copy { v: V, n: usize }
struct P: forget copy { lo: usize, hi: usize }
fn need(i: usize, n: usize) -> usize requires i < n { i }
fn setv(v: &mut V) -> Unit { v.len = 2usize }
fn g(v: &V) -> Option<usize> ensures Some(i) => i < v.len {
    if 0usize < v.len { Some<usize>(sub_proved(v.len, 1usize)) } else { None<usize>() }
}
fn gle(v: &V) -> Option<usize> ensures Some(i) => i <= v.len {
    Some<usize>(v.len)
}
fn gp(v: &V) -> Option<P> ensures Some(p) => p.lo < v.len {
    if 0usize < v.len { Some<P>(P { lo: sub_proved(v.len, 1usize), hi: 0usize }) } else { None<P>() }
}
fn fg<T: copy>(v: &V, t: T) -> Option<usize> ensures Some(i) => i < v.len { g(v) }

fn f(v: &V) -> Option<usize> ensures Some(i) => i < v.len {
    let k = match g(v) { Some(x) => { let x = 100usize; x }, None => return None<usize>() }; Some<usize>(k)
}
fn qh<T: copy>(v: &V, t: T) -> usize {
    let i = match f(v) { Some(x) => x, None => return 0usize };
    need(i, v.len)
}
fn main() -> usize {
    let v = V { len: 4usize };
    let w = V { len: 100usize };
    qh<u8>(&v, 1u8)
}
