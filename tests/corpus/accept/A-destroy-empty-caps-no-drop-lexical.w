// corpus.md §5.W.4 A-destroy-empty-caps-no-drop-lexical ✅ R-DropRow clause 9: `destroy[]` of a struct with no destructor of its own leaves its nested glue lexical, at run time as in the checker
// `Two` has no `drop`, so `destroy[] t` gives `File`'s glue the `fs` in scope. The run time took the empty list as the pool, and the glue found no `Fs` there (`violation[ambient]`), where the checker and native code resolve it lexically.
//~ OUTCOME value ()
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler HFs for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct Two: destruct { f: File }
fn main() -> Unit {
    with fs = HFs { let t = Two { f: File { fd: 1 } }; destroy[] t }
}
