// corpus.md §5.L.9 R-tracked-param-glue ❌ R-DropRow

// `rel` releases a `Tracked[File]`, whose glue needs `Fs`: `rel` has none.
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn rel(t: Tracked[File]) -> Unit { destroy t }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        rel(t)
    }
}
//| fn main() -> Unit {
//|     with fs = FsLog {
//|         let t = tracked_arena();
//|         let x = alloc_ref(t, File { fd: 1 });
//|         rel(t)
//|     }
//| }
