// corpus.md §5.K.168 A-canon-param-glue-nested-row ✅ R-Canon, R-DropRow: R-canon-param-glue-nested with `Fs` in both rows, supplied at the installation: `U = D`'s glue closes through the row's `Fs`
// Decision 5210 (R-Canon clause 11): the nested declaration's pool is `Consume`'s row `{ Fs }`, which `D`'s glue needs. Trace `close`, value 0.
//~ OUTCOME value 0
//~ TRACE close
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Fs }; }
effect Use<Self_> { tail op use_(x: Self_) -> Unit row { Fs }; }
handler DropIt<T>[fs: Fs] for Consume<T> { tail consume(x: T) { destroy x } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct P<U>: destruct { u: U }
struct Q<K>: destruct { k: K }
canon<U> Consume<P<U>> = DropIt<P<U>>;
handler UseQ<K>[fs: Fs, c: Consume<K>] for Use<Q<K>> { tail use_(x: Q<K>) { match x { Q(k) => c.consume(k) } } }
canon<K: canon(Consume)> Use<Q<K>> = UseQ<K>;
fn main() -> Int {
    with fs = FsLog {
        with h = canon Use<Q<P<D>>>[fs] { h.use_(Q<P<D>> { k: P<D> { u: D { x: 1 } } }) };
        0
    }
}
