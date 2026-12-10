// corpus.md §5.T A-enum-destroy-caps ✅ Explicit capabilities on `destroy[fs] e` are the pool the enum variant payload's destructor draws from
//~ OUTCOME value 0
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
enum E: destruct { Open(File), Closed }
fn kill[fs: Fs](e: E) -> Unit { destroy[fs] e }
fn main() -> Int {
    with fs = FsLog {
        kill[fs](Open(File { fd: 1 }))
    };
    0
}
