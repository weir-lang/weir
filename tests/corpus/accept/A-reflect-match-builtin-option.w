// corpus.md §5.W.17 A-reflect-match-builtin-option ✅ W-FieldLoop: `comptime match` on an `Option` a built-in made reflects its payload at its type argument

// `checked_add` makes the `Some(253u8)` that `clone_of<Option<u8>>` copies: the arm runs once, for `Some`, with `f` the payload's type `u8` (W-FieldLoop clause 6), so `canon Clone<f>` resolves to `CloneU8`. A built-in's `Option` or `Result` carries its type arguments as a literal's does (decision 823). Value 253, trace `u8`.
// --- shared setup ---
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_; }
handler CloneU8 for Clone<u8> { tail clone(__self: &u8) { event("u8"); *__self } }
canon Clone<u8> = CloneU8;
fn clone_of<T: reflect(Clone)>(x: &T) -> T {
    comptime match &*x {
        [v](p) => [v] { [f]: with h = canon Clone<f> { h.clone(&p.[f]) } },
    }
}
// --- case ---
//~ OUTCOME value 253
//~ TRACE u8
fn main() -> u8 {
    let o = checked_add(250u8, 3u8);
    let c = clone_of<Option<u8>>(&o);
    match c { Some(x) => x, None => 0u8 }
}
