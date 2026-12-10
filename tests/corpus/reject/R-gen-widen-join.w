// corpus.md §5.L.17 R-gen-widen-join ❌ W-Type
// Handles into one pool whose slots hold different release lists have no join (decision 238): `g` would admit a `File`-holding owner while `ge` still reads its slot as a bare `Tracked`, which `gen_free` hands back for release without `Fs` (ambient monitor).
//~ ERROR W-Type @16
//~ ERROR W-Type @19
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, pn: Panic]() -> Unit {
    let back = with fs = FsLog {
        let p = pool[al]();
        let ge = gen_new(p, tracked_arena[al]());
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        let gf = gen_new(p, t);
        let g = if coin() { ge } else { gf };
        let u = tracked_arena[al]();
        let y = alloc_ref(u, File { fd: 2 });
        let old = gen_set[pn](g, u);
        destroy old;
        let back = gen_free[pn](p, ge);
        destroy p;
        back
    };
    destroy back
}
