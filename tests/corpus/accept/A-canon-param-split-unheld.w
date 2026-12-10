// corpus.md §5.K.168 A-canon-param-split-unheld ✅ R-Canon, R-DropRow: `canon<U, K> Split<Pair<U, K>, K> = TakeB<U, K>` at `K = D`: the clause destroys the `Pair`'s `U` and hands the `K` back, so only `U`'s instance meets the pool
// Decision 5210 (R-Canon clause 11): a declaration's parameter is held to the pool of each argument whose drop row names it; `D`'s glue needs `Fs`, outside `Split`'s empty row, and is run by `main`, which has `fs`. Trace `v, close`, value 2.
//~ OUTCOME value 2
//~ TRACE v, close
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Split<Self_, K> { tail op split(x: Self_) -> K; }
handler TakeB<T, K> for Split<Pair<T, K>, K> { tail split(x: Pair<T, K>) { match x { Pair(a, b) => { destroy a; b } } } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct V: destruct { x: Int } drop { event("v") }
struct Pair<A, B>: destruct { a: A, b: B }
canon<U, K> Split<Pair<U, K>, K> = TakeB<U, K>;
fn main() -> Int {
    with fs = FsLog {
        let d = with h = canon Split<Pair<V, D>, D> { h.split(Pair<V, D> { a: V { x: 1 }, b: D { x: 2 } }) };
        let n = d.x;
        destroy d;
        n
    }
}
