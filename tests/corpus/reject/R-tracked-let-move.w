// corpus.md §5.L.9 R-tracked-let-move ❌ R-DropRow

// A tracked owner's release list is in its type, so `let t2 = t` keeps it: releasing `t2` runs `File`'s glue, which needs `Fs`.
//~ ERROR R-DropRow @13
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let x = alloc_ref(t, File { fd: 1 });
    let t2 = t;
    destroy t2
}
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let x = alloc_ref(t, File { fd: 1 });
//|     let t2 = t;
//|     destroy t2
//| }
