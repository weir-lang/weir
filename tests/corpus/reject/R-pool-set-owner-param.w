// corpus.md §5.D.1 R-pool-set-owner-param ❌ R-Store
// `put` stores the owner it is handed in a caller's pool: the owner depends on its backing `al2` (R-Owner clause 5), which `put` cannot make the pool depend on, and the pool's release outlives `al2`'s `with` (decision 641). Ambient monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation ambient
use std::alloc::{FixedBuffer};
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn put<r: region>[pn: Panic, fs: Fs](g: Gen[r] Tracked[File], t: Tracked[File]) -> Unit {
    let old = gen_set[pn](g, t);
    destroy old
}
fn main[al: Alloc, pn: Panic, p: Process]() -> Unit {
    let buf = array_repeat(0u8, 65536);
    with fs = FsLog {
        let pl = pool[al]();
        let g: Gen[pl] Tracked[File] = gen_new(pl, tracked_arena[al]());
        with al2 = FixedBuffer[p](array_view_mut(&mut buf), 0usize) {
            let t = tracked_arena[al2]();
            let u = with t { let x = alloc_ref(t, File { fd: 1 }); () };
            put[pn, fs](g, t)
        };
        destroy pl
    }
}
