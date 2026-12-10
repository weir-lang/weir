// corpus.md §5.L.17 A-clause-param-fn-wider ✅ W-Type
// The op passes a callback ready for `Tracked[File]`; a clause may declare it as taking bare `Tracked`, which it is ready for too (decision 239; value `()`, trace empty).
//~ OUTCOME value ()
//~ TRACE
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
effect Run { tail op run(f: fn(Tracked[File]) -> Unit) -> Unit; }
handler R[al: Alloc] for Run {
    tail run(f: fn(Tracked) -> Unit) { let t = tracked_arena[al](); f(t) }
}
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        with r = R[al] { r.run(|t: Tracked[File]| -> Unit { destroy t }) }
    }
}
