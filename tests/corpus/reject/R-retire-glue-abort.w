// corpus.md §5.L.10 R-retire-glue-abort ❌ R-DropRow; Core W reports R-Bound
// A handler whose state holds a `File` destroys it in its `finally`, running `File`'s glue with the `Throw` the installation supplies, at its declared `raise` kind: A ∈ ω_drop. Core W reports R-Bound (decision 125): the glue is checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` that supplies the capability.
//~ ERROR R-Bound @10
effect K { tail op k() -> Unit; }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
struct File: destruct { fd: Int } drop[t: Throw] { t.throw("from drop") }
handler Keep[t: Throw](f: File) for K { tail k() { () } finally { let f = self.f; destroy f } }
fn main() -> Unit {
    with t = Catch {
        with k = Keep[t](File { fd: 1 }) { k.k() }
    }
}
//| handler Keep(f: File) for K with t: Throw {
//|     fn k() {}
//|     finally { let f = self.f; destroy f }
//| }
//| fn main() {
//|     with t = Catch {
//|         with k = Keep[t](File { fd: 1 }) { k.k() }
//|     }
//| }
