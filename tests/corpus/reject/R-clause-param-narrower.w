// corpus.md §5.L.17 R-clause-param-narrower ❌ W-Type
// A clause binds what the perform site passed, so its parameter type must admit the op's (decision 239): `put` declared bare `Tracked` would release the `File`-holding owner without `Fs` (ambient monitor).
//~ ERROR W-Type @9
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
effect Sink { tail op put(x: Tracked[File]) -> Unit; }
handler Eat for Sink { tail put(x: Tracked) { destroy x } }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        with s = Eat {
            let t = tracked_arena[al]();
            let x = alloc_ref(t, File { fd: 1 });
            s.put(t)
        }
    }
}
