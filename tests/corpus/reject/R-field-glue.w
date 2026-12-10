// corpus.md §5.K.3 R-field-glue ❌ R-DropRow

// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
// droprow(Holder) includes its field's drop row {Fs}, and Fs is not in Δ.
//~ ERROR R-DropRow @12
//~ UNCHECKED violation ambient
struct Holder: destruct { f: File }
fn main() -> Unit { let h = Holder { f: File { fd: 1 } }; destroy h }
//| struct Holder: destruct { f: File }
//| let h = Holder { f: File { fd: 1 } }; destroy h
