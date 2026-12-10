// corpus.md §5.D.1 A-pool-set-stale-halt ✅ A stale `gen_set` under the root `Panic` halts holding the value `t` it was handed, as a call holds its arguments: nothing unwinds, so nothing is dropped
//~ OUTCOME halt "stale pool handle"
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn put<r: region>[pn: Panic, fs: Fs](g: Gen[r] File, t: File) -> Unit {
    let old = gen_set[pn](g, t); destroy old
}
fn main[al: Alloc, pn: Panic]() -> Unit {
    with fs = FsLog {
        let p = pool[al](); let g: Gen[p] File = gen_new(p, File { fd: 0 });
        let g2 = g; let t = File { fd: 1 }; let back = gen_free[pn](p, g);
        put[pn, fs](g2, t);
        destroy back;
        destroy p
    }
}
