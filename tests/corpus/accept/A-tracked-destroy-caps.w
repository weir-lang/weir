// corpus.md §5.K.3 A-tracked-destroy-caps ✅ R-DropRow

// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
// releasing `r` with its release row {Fs} supplied explicitly.
//~ OUTCOME value ()
//~ TRACE close
fn main[al: Alloc]() -> Unit { with fs = FsLog { let r = tracked_arena[al](); let f = alloc_ref(r, File { fd: 1 }); destroy[fs] r } }
//| let r = tracked_arena(); let f = alloc_ref(r, File { fd: 1 }); destroy[fs] r   // trace: close
