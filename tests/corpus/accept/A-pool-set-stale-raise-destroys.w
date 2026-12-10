// corpus.md §5.K.74 A-pool-set-stale-raise-destroys ✅ A stale `gen_set` under a `raise` `Panic` owns the value it was handed, as an allocation owns its value: the panic's unwind destroys the owner `t` (trace `caught`)
// `gen_set` evaluates both operands, then checks the generation; `t` is its own operand at that panic site, so the unwind destroys it with the capabilities in scope, checked there as `destroy` (R-Edge clause 11, decision 759). Until decision 759 `t` was pending and unguardable, and this case was R-pool-set-stale-raise (W-ExplicitDrop, hole H05 of decision 287).
//~ OUTCOME value ()
//~ TRACE caught
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, pr: Panic]() -> Unit {
    with fs = FsLog {
        let p = pool[al](); let g: Gen[p] Tracked[File] = gen_new(p, tracked_arena[al]());
        let g2 = g; let t = tracked_arena[al](); let back = gen_free[pr](p, g);
        with pn = CatchPanic { let old = gen_set[pn](g2, t); destroy old };
        destroy back;
        destroy p
    }
}
