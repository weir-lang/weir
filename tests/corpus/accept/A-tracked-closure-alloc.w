// corpus.md §5.L.9 A-tracked-closure-alloc ✅ As R-tracked-closure-alloc inside the `with` of `FsLog`


//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        let t = tracked_arena[al]();
        let f = || -> Unit { let x = alloc_ref(t, File { fd: 1 }); () };
        f();
        destroy t
    }
}
//| fn main() -> Unit {
//|     with fs = FsLog {
//|         let t = tracked_arena();
//|         let f = || -> Unit { let x = alloc_ref(t, File { fd: 1 }); () };
//|         f();
//|         destroy t
//|     }
//| }
