// corpus.md §5.K A-ensure-fact-value-of-canon-with ✅ R-EnsureFact clause 4: the value of a call that ensures it, answered past the `with` of a canonical handler or of a handler around that, in a payload, an integer or a field
//~ OUTCOME value 3
struct B: forget { len: usize }
struct P: forget copy { lo: usize }
struct K: forget copy {}
effect Od<S> { tail op cmp(s: &S) -> Int row {}; }
handler HO for Od<K> shared { tail cmp(s: &K) { 1 } }
canon Od<K> = HO;
effect N { tail op note() -> Unit; }
handler HN for N { tail note() { () } }
fn find[o: Od<K>](b: &B) -> Option<usize> ensures Some(i) => i < b.len {
    if o.cmp(&K {}) < 1 { None<usize>() } else if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() }
}
fn half(b: &B) -> usize ensures result <= b.len { b.len }
fn low(b: &B) -> P ensures result.lo <= b.len { P { lo: b.len } }
fn payload[n: N](v: &B) -> Option<usize> ensures Some(i) => i < v.len {
    n.note();
    with o = canon Od<K> { find[o](v) }
}
fn number(v: &B) -> usize ensures result <= v.len { with n = HN { with o = canon Od<K> { half(v) } } }
fn field(v: &B) -> P ensures result.lo <= v.len { with o = canon Od<K> { low(v) } }
fn main() -> usize {
    let v = B { len: 1usize };
    let a = with n = HN { match payload[n](&v) { Some(i) => i +% 1usize, None => 9usize } };
    a +% number(&v) +% field(&v).lo
}
