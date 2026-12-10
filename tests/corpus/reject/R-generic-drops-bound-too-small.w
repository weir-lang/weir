// corpus.md §5.V R-generic-drops-bound-too-small ❌ R-DropRow
// `kill<T: drops {lg}>[lg: Log, fs: Fs]` declares `T: drops {lg}`, so instantiating `T = File` (whose destructor requires `Fs`) is rejected: `lg` does not supply `Fs` (R-DropRow). Static only: the run finds `fs` in scope after `caps` (decision 2160), but the bound is the interface a caller is held to.
//~ ERROR R-DropRow @11
effect Log { tail op log(m: Str) -> Unit; }
effect Fs { tail op close(fd: Int) -> Unit; }
handler HLog for Log { tail log(m: Str) { event(m) } }
handler HFs for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn kill<T: drops {lg}>[lg: Log](x: T) -> Unit { destroy[lg] x }
fn main() -> Unit {
    with lg = HLog { with fs = HFs { kill<File>[lg](File { fd: 1 }) } }
}
