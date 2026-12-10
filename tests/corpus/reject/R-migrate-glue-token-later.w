// corpus.md §5.O.8 R-migrate-glue-token-later ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-migrate-excl-token-glue with `File { fd: 1 }` made after the suspension: its glue resolves the exclusive `fs` at the `destroy` (migration monitor). As R-migrate-excl-token-glue with `f` made after the migration: its glue resolves the exclusive `fs` at the `destroy`, on the new thread.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog(tag: Int) for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main() -> Unit { with mv = WorkStealing {
    with fs = FsLog(0) {
        shield { mv.readable() };
        let f = File { fd: 1 };
        destroy f
    }
} }
