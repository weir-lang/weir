// corpus.md §5.L.3 R-new-abort-glue-cap ❌ R-DropRow

// An aborting allocation destroys the value `new` allocates for, there: `File`'s glue performs `Fs`, and none is in scope at the `new` (ambient monitor) (R-Edge clause 2, decision 451).
//~ ERROR R-DropRow @10
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
handler Refuse for Alloc { fallible alloc(l: Layout) { abort(0) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    with a = Refuse { let b = new[a] File { fd: 1 }; loop {} }
}
