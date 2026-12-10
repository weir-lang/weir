// corpus.md §5.V A-generic-drops-nested ✅ R-DropRow
// `destroy[fs, lg] x` inside a generic function `kill_pair<T: drops {fs, lg}>` supplies capabilities as a pool to every glue the destruction runs, including nested fields.
//~ OUTCOME value ()
//~ TRACE close, log
effect Fs { tail op close(fd: Int) -> Unit; }
effect Log { tail op log(m: Str) -> Unit; }
handler HFs for Fs { tail close(fd: Int) { event("close") } }
handler HLog for Log { tail log(m: Str) { event(m) } }
struct Inner: destruct { m: Str } drop[lg: Log] { lg.log(self.m) }
struct Outer: destruct { fd: Int, inner: Inner } drop[fs: Fs] { fs.close(self.fd) }
fn kill_pair<T: drops {fs, lg}>[fs: Fs, lg: Log](x: T) -> Unit { destroy[fs, lg] x }
fn main() -> Unit {
    with fs = HFs {
        with lg = HLog {
            let o = Outer { fd: 3, inner: Inner { m: "log" } };
            kill_pair<Outer>[fs, lg](o)
        }
    }
}
