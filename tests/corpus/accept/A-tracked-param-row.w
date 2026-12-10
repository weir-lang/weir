// corpus.md §5.L.9 A-tracked-param-row ✅ `rel` declares the release list it takes, and the `Fs` its release needs


//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn rel[fs: Fs](t: Tracked[File]) -> Unit { destroy t }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        rel[fs](t)
    }
}
//| fn rel[fs: Fs](t: Tracked[File]) -> Unit { destroy t }
//| fn main() -> Unit {
//|     with fs = FsLog {
//|         let t = tracked_arena();
//|         let x = alloc_ref(t, File { fd: 1 });
//|         rel[fs](t)
//|     }
//| }
