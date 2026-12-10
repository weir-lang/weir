// corpus.md §5.K.3 R-drop-box-glue ❌ R-DropRow

// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
// destroying `Box[_] File` runs File's drop glue, so Fs must be in Δ.
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
fn main[alloc: Alloc, fr: Free]() -> Unit { let b = new[alloc] File { fd: 1 }; destroy b }
//| let b = new[alloc] File { fd: 1 }; destroy b
