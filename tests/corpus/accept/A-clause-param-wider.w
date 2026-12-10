// corpus.md §5.L.17 A-clause-param-wider ✅ W-Type
// A clause may declare a parameter that covers more than the op's (decision 239): `put` is ready to release a `B` too, and releases the `File` the perform site passed under `Fs` (value `()`, trace `close`).
//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct B: destruct { x: Int } drop { event("b") }
effect Sink { tail op put(x: Tracked[File]) -> Unit; }
handler Eat[fs: Fs] for Sink { tail put(x: Tracked[File, B]) { destroy[fs] x } }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        with s = Eat[fs] {
            let t = tracked_arena[al]();
            let x = alloc_ref(t, File { fd: 1 });
            s.put(t)
        }
    }
}
