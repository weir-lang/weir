// corpus.md §5.L.3 R-new-abort-bound ❌ R-Bound

// `mk`'s inferred bound needs `a.alloc: tail`, since destroying the `File` of an aborted allocation needs `Fs`, which `mk` lacks; `Refuse` supplies a `fallible` `alloc` (ambient monitor) (decision 451).
//~ ERROR R-Bound @11
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
handler Refuse for Alloc { fallible alloc(l: Layout) { abort(0) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn mk[a: Alloc](fd: Int) -> Box[_] File { new[a] File { fd: fd } }
fn main() -> Int {
    with a = Refuse { let b = mk[a](1); loop {} }
}
