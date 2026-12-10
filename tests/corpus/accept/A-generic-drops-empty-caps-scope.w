// corpus.md §5.V A-generic-drops-empty-caps-scope ✅ R-DropRow clause 14: `destroy[] x` for `x: T` with `T: drops {fs}` finds `fs` in scope, as `destroy x` does
// Was R-DropRow while a written `caps` had to name every capability of the bound; an empty `caps` adds nothing before scope (decision 2160).
//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler HFs for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn kill<T: drops {fs}>[fs: Fs](x: T) -> Unit { destroy[] x }
fn main() -> Unit {
    with fs = HFs { kill<File>[fs](File { fd: 1 }) }
}
