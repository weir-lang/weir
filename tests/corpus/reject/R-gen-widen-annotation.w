// corpus.md §5.L.17 R-gen-widen-annotation ❌ W-Type
// `Gen[r] T` is invariant (decision 238): `g2` would be a copy of `g` that admits a `File`-holding owner, `gen_set` would store one through it, and `gen_free` through `g` would hand it back as a bare `Tracked`, released without `Fs` (ambient monitor).
//~ ERROR W-Type @11
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, pn: Panic]() -> Unit {
    let p = pool[al]();
    let g: Gen[p] Tracked = gen_new(p, tracked_arena[al]());
    let g2: Gen[p] Tracked[File] = g;
    with fs = FsLog {
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        let old = gen_set[pn](g2, t);
        destroy old
    };
    let back = gen_free[pn](p, g);
    destroy back;
    destroy p
}
