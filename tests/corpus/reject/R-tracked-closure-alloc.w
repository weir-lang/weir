// corpus.md §5.L.9 R-tracked-closure-alloc ❌ R-DropRow

// An `alloc_ref` in a closure grows the captured owner's release list.
//~ ERROR R-DropRow @13
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let f = || -> Unit { let x = alloc_ref(t, File { fd: 1 }); () };
    f();
    destroy t
}
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let f = || -> Unit { let x = alloc_ref(t, File { fd: 1 }); () };
//|     f();
//|     destroy t
//| }
