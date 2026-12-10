// corpus.md §5.K.74 R-pool-set-stale-bound ❌ R-Bound: `put`'s stale-`gen_set` destruction of `t` needs an `Fs` it lacks, and that failure needs `pn.panic`'s A edge, so `put`'s bound narrows `pn.panic` to `terminal`, which `main`'s `raise` handler does not satisfy
// The destruction a stale `gen_set` checks is checked under its A edge (`Checker::under`, R-Edge clause 11, decision 759), as R-new-abort-bound's allocation is. Unchecked, the unwind runs `File`'s glue with no `Fs` (ambient monitor).
//~ ERROR R-Bound @13
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn put<r: region>[pn: Panic](g: Gen[r] File, t: File) -> File { gen_set[pn](g, t) }
fn main[al: Alloc, pr: Panic]() -> Unit {
    with fs = FsLog {
        let p = pool[al](); let g: Gen[p] File = gen_new(p, File { fd: 0 }); let g2 = g; let back = gen_free[pr](p, g);
        with pn = CatchPanic { let old = put[pn](g2, File { fd: 1 }); destroy old };
        destroy back;
        destroy p
    }
}
