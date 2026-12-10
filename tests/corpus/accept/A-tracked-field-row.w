// corpus.md §5.L.9 A-tracked-field-row ✅ A struct field names the release list of the owner it holds; destroying the struct releases it


//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct H: destruct { t: Tracked[File] }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        let h = H { t: t };
        destroy h
    }
}
//| fn main() -> Unit {
//|     with fs = FsLog {
//|         let t = tracked_arena();
//|         let x = alloc_ref(t, File { fd: 1 });
//|         let h = H { t: t };
//|         destroy h
//|     }
//| }
