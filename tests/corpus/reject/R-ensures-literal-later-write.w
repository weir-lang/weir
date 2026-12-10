// corpus.md §5.W.3 R-ensures-literal-later-write ❌ R-EnsureFact: a returned `P { lo: k, hi: { k = 0; 0 } }` holds `k`'s old value in `lo`, but its later field rewrites `k`, so `k`'s term read after the literal is not `lo`'s value; refused under `result.lo` and under a payload guard, and run unchecked the caller's `need(100, 4)` fires `fact`
// A literal's field stands for its term only where evaluating the literal's fields writes nothing (clause 2, as R-Invariant clause 2 reads a literal).
//~ ERROR R-EnsureFact @11
//~ ERROR R-EnsureFact @15
//~ UNCHECKED violation fact
struct V: forget copy { len: usize }
struct P: forget copy { lo: usize, hi: usize }
fn need(i: usize, n: usize) -> usize requires i < n { i }
fn whole(v: &V) -> P requires 0usize < v.len ensures result.lo < v.len {
    let k = 100usize;
    P { lo: k, hi: { k = 0usize; 0usize } }
}
fn payload(v: &V) -> Option<P> ensures Some(p) => p.lo < v.len {
    let k = 100usize;
    if 0usize < v.len { Some<P>(P { lo: k, hi: { k = 0usize; 0usize } }) } else { None<P>() }
}
fn main() -> usize {
    let v = V { len: 4usize };
    let a = if 0usize < v.len { need(whole(&v).lo, v.len) } else { 0usize };
    let b = match payload(&v) { Some(p) => need(p.lo, v.len), None => 0usize };
    a +% b
}
