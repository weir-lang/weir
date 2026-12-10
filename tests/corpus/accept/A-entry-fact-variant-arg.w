// corpus.md §5.W.3 A-entry-fact-variant-arg ✅ R-EntryFact: a variant or struct literal argument whose values are inert is inert
// A literal runs no code, so `At<usize>(i)`, `No<usize>()` and `P { a: i, b: v.len }` write nothing: the arguments are inert, and `i < v.len` tested before each call is `get`'s `i < v.len` (decision 827). The same holds for `buf_replace(v, at, Empty<K, V>())` under `at < v.len` (research/stdlib.md G2). Value 4.
//~ OUTCOME value 4
struct V: forget { len: usize }
struct P: forget { a: usize, b: usize }
enum Hint<T>: forget { No, At(T) }
fn get(v: &V, i: usize, h: Hint<usize>, p: P) -> usize requires i < v.len { i }
fn main() -> usize {
    let v = V { len: 4usize };
    let i = 2usize;
    if i < v.len {
        let a = get(&v, i, At<usize>(i), P { a: i, b: 3usize });
        let b = get(&v, i, No<usize>(), P { a: 0usize, b: v.len });
        a +% b
    } else { 0usize }
}
