// corpus.md §5.V R-generic-discard-linear-T ❌ R-Linear
// Under `T: linear`, `T` may be a continuation (`owns_cont(T)` holds and `discard_abandons(T)` holds), so `discard x` is R-Linear (resume monitor when instantiated at `Cont`).
//~ ERROR R-Linear @6
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
fn drop_lin<T: linear>(x: T) -> Unit { discard x }
handler H for Park { once park() cont k { drop_lin<Cont[Unit, once]>(k) } }
fn main() -> Unit { with p = H { p.park() } }
