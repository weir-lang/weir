// corpus.md §5.K.4 A-limit-after-dyn-result ✅ R-Envelope A boxed closure's `fn` type takes no limit (R-Dyn), so a `within` after a `fn` type whose result is a `Box[_] dyn fn` is the enclosing type's

// selfhost/roundtrip.weir reads it back as the Rust parser does (selfhost/parse_ty.weir `fn_sig`).
limit la = ground { halt };
fn take(_f: fn() -> Box[_] dyn fn() -> Int within la) -> Int { 0 }
fn main() -> Int { 0 }
