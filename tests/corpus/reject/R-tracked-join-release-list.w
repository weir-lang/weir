// corpus.md §5.K.14 R-tracked-join-release-list ❌ W-Type

// The owner out of an `if` carries the union of both branches' release lists, so it does not fit a bare `Tracked` parameter. (kills `src/check/mod.rs:162:43: delete ! in join_ty`)
//~ ERROR W-Type @17
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn rel(t: Tracked) -> Unit { destroy t }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        let t = if coin() { tracked_arena[al]() } else {
            let u = tracked_arena[al]();
            let x = alloc_ref(u, File { fd: 1 });
            u
        };
        rel(t)
    }
}
//| effect Fs { tail op close(fd: Int) -> Unit; }
//| handler FsLog for Fs { tail close(fd: Int) { event("close") } }
//| struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
//| fn rel(t: Tracked) -> Unit { destroy t }
//| fn main() -> Unit {
//|     with fs = FsLog {
//|         let t = if coin() { tracked_arena() } else {
//|             let u = tracked_arena();
//|             let x = alloc_ref(u, File { fd: 1 });
//|             u
//|         };
//|         rel(t)
//|     }
//| }
