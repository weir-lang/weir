// corpus.md §5.K.14 R-fresh-queue-not-int ❌ W-Type

// `queue()` takes only an expected `Queue[T, k]` type; an `Int` annotation is a mismatch. (kills `src/check/mod.rs:224:48: replace && with || in Checker<'p>::expect_ty`)
//~ ERROR W-Type @6
fn main() -> Int {
    let x: Int = queue();
    x
}
//| fn main() -> Int {
//|     let x: Int = queue();
//|     x
//| }
