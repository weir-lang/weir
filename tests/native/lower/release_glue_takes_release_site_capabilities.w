// A tracked arena's or pool's release runs each value's glue with the capabilities in scope at the
// release, as the interpreter resolves them, not with those at the allocation.
// Replaces tests/native.rs `release_glue_takes_release_site_capabilities`.
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsA for Fs { tail close(fd: Int) { event("a") } }
handler FsB(n: Int) for Fs { tail close(fd: Int) { if self.n == 7 { event("b7") } else { event("b?") } } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let p = pool[al]();
    with fa = FsA {
        let x = alloc_ref(t, File { fd: 1 });
        let g = gen_new(p, File { fd: 2 });
        ()
    };
    with fb = FsB(7) { destroy t; destroy p };
    0
}

//> outcome: value 0
//> trace: b7, b7
