// corpus.md §5.L.17 R-gen-widen-named-join ❌ W-Type
// A struct argument may sit in a `Gen[home]` slot, so struct and enum arguments do not join by covering either (decision 238): `h` would let `gen_set` store a `File`-holding owner in `ge`'s slot, which `gen_free` hands back as a bare `Tracked`, released without `Fs` (ambient monitor).
//~ ERROR W-Type @16
//~ ERROR W-Type @19
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct H<T>: forget copy { g: Gen[home] T }
fn main[al: Alloc, pn: Panic]() -> Unit {
    let back = with fs = FsLog {
        let p = pool[al]();
        let other: Tracked[File] = tracked_arena[al]();
        let ge = gen_new(p, tracked_arena[al]());
        let gf = gen_new(p, other);
        let h = if coin() { H<Tracked> { g: ge } } else { H<Tracked[File]> { g: gf } };
        let t = tracked_arena[al]();
        let x = alloc_ref(t, File { fd: 1 });
        let old = gen_set[pn](h.g, t);
        destroy old;
        let b = gen_free[pn](p, gf);
        destroy b;
        let back = gen_free[pn](p, ge);
        destroy p;
        back
    };
    destroy back
}
