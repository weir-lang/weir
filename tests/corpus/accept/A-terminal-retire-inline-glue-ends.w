// corpus.md §5.O.6 A-terminal-retire-inline-glue-ends ✅ R-Conform

// A `terminal` clause destroys a value whose drop glue performs `Fs` and ends, so the glue run at the `destroy` takes no edge and does not diverge, and the clause reaches `pr.abort()` (R-Conform clause 6). Halt "abort", trace close.
//~ OUTCOME halt "abort"
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs shared { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
effect Die { terminal op die() -> !; }
handler Fail[fs: Fs, pr: Process] for Die {
    terminal die() {
        let f = File { fd: 1 };
        destroy f;
        pr.abort()
    }
}
fn main[pr: Process]() -> Unit { with fs = FsLog { with f = Fail[fs, pr] { f.die() } } }
