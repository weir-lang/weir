// corpus.md §5.S.1 R-spawn-capability-op-takes-type-param ❌ R-Spawn: a supplied capability's op takes a value of the callee's `T`, an `&mut Option<&K>` where it is called, through which its clause hands a view into the region the callee writes
// Under the callee's own bounds a `T` may hold an `&mut`, so an op parameter of that type is a position the instance hands values through (clauses 15 and 25), and none of the callee's types says `T` reaches `r`. R-spawn-capability-mut-field-position spells the `&mut` in the op's type. Static only.
//~ ERROR R-Spawn @11
struct K: forget copy { v: Int }
effect Put<T> { tail op put(x: T) -> Unit; }
handler St(y: &K) for Put<&mut Option<&K>> { tail put(x: &mut Option<&K>) { *x = Some<&K>(self.y) } }
fn f<T: forget, r: region>[c: Put<T>](x: T, z: Ref[r] K) -> Int { c.put(x); z.v = 6; z.v }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    with s = St(&*y) { let q = None<&K>(); f<&mut Option<&K>>[s](&mut q, y) }
}
