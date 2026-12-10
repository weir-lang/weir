// corpus.md §5.W.3 A-ensures-literal-fields ✅ R-EnsureFact: the neighbours of R-ensures-literal-later-write: a returned literal whose fields write nothing, and one after a statement rewriting `k`, are judged by `k`'s term, under `result.lo` and under a payload guard
// Only a write among the literal's own fields, after the field is evaluated, is what the inert condition rules out.
//~ OUTCOME value 3
struct V: forget copy { len: usize }
struct P: forget copy { lo: usize, hi: usize }
fn need(i: usize, n: usize) -> usize requires i < n { i }
fn whole(v: &V) -> P requires 2usize < v.len ensures result.lo < v.len {
    let k = 100usize;
    k = 2usize;
    P { lo: k, hi: 0usize }
}
fn payload(v: &V) -> Option<P> ensures Some(p) => p.lo < v.len {
    let k = 1usize;
    if k < v.len { Some<P>(P { lo: k, hi: 7usize }) } else { None<P>() }
}
fn main() -> usize {
    let v = V { len: 4usize };
    let a = if 2usize < v.len { need(whole(&v).lo, v.len) } else { 0usize };
    let b = match payload(&v) { Some(p) => need(p.lo, v.len), None => 0usize };
    a +% b
}
