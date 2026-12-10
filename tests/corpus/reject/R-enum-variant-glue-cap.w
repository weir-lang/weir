// corpus.md §5.T R-enum-variant-glue-cap ❌ R-DropRow
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
enum E: destruct { Open(File), Closed }
fn main() -> Int {
    let e = Open(File { fd: 1 });
    destroy e;
    0
}
