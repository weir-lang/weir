// corpus.md §5.D.1 R-struct-region-param-literal ❌ W-Type
// A struct declaring a region parameter is W-Type at the declaration, and a literal of it reports nothing more: type arguments instantiate only the type parameters, so a field's expected type is `u8`, not the uninstantiated `T` (decision 382).
//~ ERROR W-Type @4
struct S<r: region, T: copy>: forget { a: T, n: Int }
fn main() -> Int {
    let s = S<u8> { a: 3, n: 2 };
    s.n
}
