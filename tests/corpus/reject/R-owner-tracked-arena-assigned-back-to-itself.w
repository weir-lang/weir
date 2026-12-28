// corpus.md §5.K R-owner-tracked-arena-assigned-back-to-itself ❌ R-Owner: `t` was moved out and assigned back, and the region that `alloc_ref` names went with the value that left
//~ ERROR R-Owner @10
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let u = t;
    t = u;
    let f = || -> Unit { let x = alloc_ref(t, File { fd: 1 }); () };
    f();
    destroy t
}
