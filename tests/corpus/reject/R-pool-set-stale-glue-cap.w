// corpus.md §5.K.74 R-pool-set-stale-glue-cap ❌ R-DropRow: a stale `gen_set` destroys the value it was handed where it panics, and `File`'s glue performs `Fs`, which is not in scope there
// As R-new-abort-glue-cap for an allocation: the destruction is checked at the panic site as `destroy` would be (R-Edge clause 11, decision 759). Unchecked, the unwind runs `File`'s glue with no `Fs` (ambient monitor).
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, pr: Panic]() -> Unit {
    let p = pool[al](); let g: Gen[p] File = gen_new(p, File { fd: 0 }); let g2 = g; let back = gen_free[pr](p, g);
    with pn = CatchPanic { let old = gen_set[pn](g2, File { fd: 1 }); with fs = FsLog { destroy old } };
    with fs = FsLog { destroy back; destroy p }
}
