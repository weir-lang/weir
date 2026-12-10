// corpus.md §5.D.1 R-identity-generic-result-via-op ❌ W-Cap: `get<T>[s: Src<T>]() -> T` instantiated `get<Box[heap] P>` with a capability whose op answers an arena box
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `get`'s result: its header names a region only through `T`, its result type; the op's own result is true to the handler's `Src<Box[a] P>`.
//~ ERROR W-Cap @11
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Src<T> { tail op next() -> T; }
handler H[al: Alloc] for Src<Box[_] P> { tail next() { new[al] P { x: 1 } } }
fn get<T>[s: Src<T>]() -> T { s.next() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { with h = H[a.alloc] { let b = get<Box[heap] P>[h](); let n = b.x; forget b; n } };
    destroy a;
    n
}
