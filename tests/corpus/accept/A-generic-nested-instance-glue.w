// corpus.md §5.V A-generic-nested-instance-glue ✅ Destroying a nested instance of a generic struct runs the inner glue with the capability in scope (value 1, trace `close`)
//~ OUTCOME value 1
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler HFs for Fs { tail close(fd: Int) { event("close") } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct W<T>: destruct { v: T }
fn main() -> Int {
    let w = W<W<D>> { v: W<D> { v: D { x: 1 } } };
    let n = w.v.v.x;
    with fs = HFs { destroy w };
    n
}
