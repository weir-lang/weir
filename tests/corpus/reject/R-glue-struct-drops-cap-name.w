// corpus.md §5.V R-glue-struct-drops-cap-name ❌ R-DropRow: a generic struct's drop glue whose capability is named like the effect its `drops` bound names, but is of another effect, cannot destroy the `T` field
// The bound `drops {Fs}` names an effect, not the glue's capability `Fs: Lg` (drop glue checks its type parameters as the struct declares them, TParamsOf::Type); run unchecked, `D`'s glue finds no `Fs` handler (decision 458; hole, found by review).
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
effect Lg { tail op log(m: Str) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
handler L for Lg { tail log(m: Str) { event("log") } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct W<T>: destruct { v: T } drop[Fs: Lg] { let v = self.v; destroy v }
fn main() -> Unit { with fs = FsLog { with l = L { let w = W<D> { v: D { x: 1 } }; destroy w } } }
