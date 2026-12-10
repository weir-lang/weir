// corpus.md §5.W R-unwrap-no-panic ❌ R-PanicSite
// `unwrap` on `Option<T>` may panic on `None`, so calling it without a `Panic` capability is R-PanicSite (`UNCHECKED violation ambient` when the `Option` is `None`).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn take(o: Option<u32>) -> u32 {
    unwrap<u32>(o)
}
fn main() -> u32 {
    take(None<u32>)
}
//| pub fn take(o: Option<u32>) -> u32 { o.unwrap() }
