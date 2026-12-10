// corpus.md §5.L.9 R-tracked-param-row ❌ W-Type

// `rel`'s parameter type `Tracked` lists no stored values, so it cannot take an owner holding a `File`.
//~ ERROR W-Type @13
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn rel(t: Tracked) -> Unit { destroy t }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let x = alloc_ref(t, File { fd: 1 });
    rel(t)
}
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let x = alloc_ref(t, File { fd: 1 });
//|     rel(t)
//| }
