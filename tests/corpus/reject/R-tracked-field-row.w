// corpus.md §5.L.9 R-tracked-field-row ❌ W-Type

// A struct field `Tracked` lists no stored values, so it cannot hold an owner holding a `File`.
//~ ERROR W-Type @13
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct H: destruct { t: Tracked }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let x = alloc_ref(t, File { fd: 1 });
    let h = H { t: t };
    destroy h
}
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let x = alloc_ref(t, File { fd: 1 });
//|     let h = H { t: t };
//|     destroy h
//| }
