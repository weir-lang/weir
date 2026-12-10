// corpus.md §5.V A-glue-struct-drops-effect ✅ R-DropRow: a generic struct's own drop glue destroys its `T: drops {Fs}` field with an `Fs` capability it takes, since a struct's bound names effects (value `()`, trace `close`)
// R-glue-struct-drops-cap-name's neighbour: the glue's `fs: Fs` supplies the bound's `Fs` (drops.rs check_destroy_value, matched by effect under a type's parameters).
//~ OUTCOME value ()
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct W<T>: destruct { v: T } drop[fs: Fs] { let v = self.v; destroy[fs] v }
fn main() -> Unit { with fs = FsLog { let w = W<D> { v: D { x: 1 } }; destroy[fs] w } }
