// corpus.md §5.D R-arena-ref-file ❌ R-RegionRef(arena: needs_drop)

// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
// An arena runs no destructors.
//~ ERROR R-RegionRef @10
fn main[al: Alloc]() -> Unit { with fs = FsLog { let r = arena[al](); let f = alloc_ref(r, File { fd: 1 }); () } }
//| let r = arena();  r.alloc_ref(File::open(p)?);
