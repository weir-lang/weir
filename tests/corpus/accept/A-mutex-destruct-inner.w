// corpus.md §5.V A-mutex-destruct-inner ✅ W-ExplicitDrop, R-DropRow
// `Mutex[T]` has `T`'s destruction kind and drop row (systems.md §5.3): `Mutex[G]` is `destruct` and `destroy[fs] m` passes explicit capabilities to `G`'s drop glue and runs nested field glue.
//~ OUTCOME value 7
//~ TRACE drop_g, drop_inner
effect Fs { tail op close(fd: Int) -> Unit; }
handler HFs for Fs { tail close(fd: Int) { event("drop_g") } }
struct Inner: destruct { x: Int } drop { event("drop_inner") }
struct G: destruct { n: Int, inner: Inner } drop[fs: Fs] { fs.close(self.n) }
fn main[l: Lock]() -> Int {
    let m = mutex(G { n: 5, inner: Inner { x: 1 } });
    let v = l.with_lock(&m, |g: &mut G| -> Int {
        g.n = g.n +% 2;
        g.n
    });
    with fs = HFs {
        destroy[fs] m
    };
    v
}
