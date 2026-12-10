// corpus.md §5.L.17 R-clause-param-fn-narrower ❌ W-Type
// The op passes a callback ready for bare `Tracked` only; a clause declaring it as taking `Tracked[File]` would hand it a `File`-holding owner, which the caller's closure releases without `Fs` (decision 239; ambient monitor).
//~ ERROR W-Type @10
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
effect Run { tail op run(f: fn(Tracked) -> Unit) -> Unit; }
handler R[al: Alloc] for Run {
    tail run(f: fn(Tracked[File]) -> Unit) {
        with fs = FsLog {
            let t = tracked_arena[al]();
            let x = alloc_ref(t, File { fd: 1 });
            f(t)
        }
    }
}
fn main[al: Alloc]() -> Unit {
    with r = R[al] { r.run(|t: Tracked| -> Unit { destroy t }) }
}
