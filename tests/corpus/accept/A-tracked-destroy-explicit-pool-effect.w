// corpus.md §5.O.6 A-tracked-destroy-explicit-pool-effect ✅ R-DropRow

// A-tracked-destroy-explicit-pool with a user effect: the release's glue runs the supplied `fs`, not the innermost
// `Fs` at the destroy site. Before the fix the interpreter ran `fs2` (trace close2), silently. Value (), trace close1.
//~ OUTCOME value ()
//~ TRACE close1
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close1") } }
handler FsLog2 for Fs { tail close(fd: Int) { event("close2") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog { let r = tracked_arena[al](); let f = alloc_ref(r, File { fd: 1 }); with fs2 = FsLog2 { destroy[fs] r } }
}
//| effect Fs { tail op close(fd: Int) -> Unit; }
//| handler FsLog for Fs { tail close(fd: Int) { event("close1") } }
//| handler FsLog2 for Fs { tail close(fd: Int) { event("close2") } }
//| struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
//| fn main() -> Unit {
//|     with fs = FsLog { let r = tracked_arena(); let f = alloc_ref(r, File { fd: 1 }); with fs2 = FsLog2 { destroy[fs] r } }
//| }
