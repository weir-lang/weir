// corpus.md §5.K.74 A-pool-set-stale-raise-callee-destroys ✅ A-pool-set-stale-raise-destroys through `put`: the stale `gen_set` destroys `t` with `put`'s `fs`, so `put` needs no `pn.panic: terminal` (trace `close, caught, close`)
// Until decision 759 `t` was pending across the A edge, `put`'s bound narrowed `pn.panic` to `terminal`, and `main`'s `raise` handler was R-Bound (R-pool-set-stale-raise-callee). The unwind destroys `t` (`close`) before the `raise` clause runs (`caught`); `back`'s destruction is the second `close`.
//~ OUTCOME value ()
//~ TRACE close, caught, close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn put<r: region>[pn: Panic, fs: Fs](g: Gen[r] File, t: File) -> Unit {
    let old = gen_set[pn](g, t); destroy old
}
fn main[al: Alloc, pr: Panic]() -> Unit {
    with fs = FsLog {
        let p = pool[al](); let g: Gen[p] File = gen_new(p, File { fd: 0 });
        let g2 = g; let t = File { fd: 1 }; let back = gen_free[pr](p, g);
        with pn = CatchPanic { put[pn, fs](g2, t) };
        destroy back;
        destroy p
    }
}
