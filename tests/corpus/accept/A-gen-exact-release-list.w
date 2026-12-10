// corpus.md §5.L.17 A-gen-exact-release-list ✅ W-Type
// A `Gen` handle names its slot's type exactly (decision 238), so `gen_new` takes it from context as `Mutex::new` does: the slot is created as `Tracked[File]` from a bare `Tracked`, every copy of `g` agrees, and the owner `gen_set` stores is released under `Fs` (value `()`, trace `close`).
//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, pn: Panic]() -> Unit {
    with fs = FsLog {
        let p = pool[al]();
        let g: Gen[p] Tracked[File] = gen_new(p, tracked_arena[al]());
        let g2 = g;
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        let old = gen_set[pn](g2, t);
        destroy old;
        let back = gen_free[pn](p, g);
        destroy back;
        destroy p
    }
}
