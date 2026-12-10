// corpus.md §5.L.6 R-migrate-excl-token-glue ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// Drop glue resolves its capabilities lexically at the `destroy`: `f`'s glue performs on the exclusive `fs` after the task may have moved.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog(tag: Int) for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main() -> Unit { with mv = WorkStealing {
    with fs = FsLog(0) {
        let f = File { fd: 1 };
        shield { mv.readable() };
        destroy f
    }
} }
//| fn main() -> Unit {
//|     with fs = FsLog(0) {
//|         let f = File { fd: 1 };
//|         shield { mv.readable() };
//|         destroy f
//|     }
//| }
