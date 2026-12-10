// corpus.md §5.K.3 R-forget-tracked ❌ R-Forget

// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
// releasing a tracked region runs registered destructors, so the owner is `destruct`.
//~ ERROR R-Forget @10
fn main[al: Alloc]() -> Unit { with fs = FsLog { let t = tracked_arena[al](); let f = alloc_ref(t, File { fd: 1 }); forget t } }
//| let t = tracked_arena(); let f = alloc_ref(t, File { fd: 1 }); forget t
