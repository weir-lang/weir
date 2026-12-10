// corpus.md §5.W R-panic-detail-no-panic ❌ R-PanicSite
// `panic_detail` always panics, so calling it without a `Panic` capability is R-PanicSite (`UNCHECKED violation ambient`: the run reaches it with none to perform on).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn check(ok: Bool) -> Int {
    if ok { 1 } else { panic_detail("check failed", b"left 1, right 2") }
}
fn main() -> Int {
    check(false)
}
