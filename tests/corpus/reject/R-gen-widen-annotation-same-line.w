// corpus.md §5.L.17 R-gen-widen-annotation-same-line ❌ W-Type
// R-gen-widen-annotation with the widening copy on the line of the `gen_new` it copies: only a `gen_new` that is the annotated initialiser's value takes its slot type from the annotation (`check_gen_op`'s expected element), so `g2` copying `g` is still a widening, and `gen_free` through `g` hands a `File`-holding owner back as a bare `Tracked`, released without `Fs` (ambient monitor). Found by `model-gen-diff` (round 3941, seed 10732), where `KW.check` let the annotation retype `g`'s handle.
//~ ERROR W-Type @10
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, pn: Panic]() -> Unit {
    let p = pool[al]();
    let g: Gen[p] Tracked = gen_new(p, tracked_arena[al]()); let g2: Gen[p] Tracked[File] = g;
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
