// corpus.md §5.D A-tracked-file ✅ R-RegionRef(tracked)

// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
// The release row of `r` is `{fs}`.
//~ OUTCOME value ()
//~ TRACE close
fn main[al: Alloc]() -> Unit {
    with fs = FsLog { let r = tracked_arena[al](); let f = alloc_ref(r, File { fd: 1 }); destroy r }
}
