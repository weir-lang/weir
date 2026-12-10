// corpus.md §5.D.1 R-identity-handler-generic-installed-region ❌ W-ExplicitDrop, W-Type: `H<T> for Put<T>` installed `H<Ref[a] P>` and handed a `Ref` into another arena
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `put`'s argument: the handled `Put<Ref[a] P>` names a region only through the installation's type argument, which the installation keeps (decision 12872's `install`, `identity_op`).
//~ ERROR W-ExplicitDrop @8
//~ ERROR W-Type @9
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Put<T> { tail op put(v: T) -> Int; }
handler H<T> for Put<T> { tail put(v: T) { 1 } }
fn main[al: Alloc]() -> Int { let a = arena[al](); let b = arena[al](); let r = alloc_ref(b, P { x: 1 }); let n = with h = H<Ref[a] P> { h.put(r) }; destroy a; destroy b; n }
