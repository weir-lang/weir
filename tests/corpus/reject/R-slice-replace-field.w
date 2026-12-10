// corpus.md §5.W.9 R-slice-replace-field ❌ W-Type: `replace` of a slice's non-length field
// A slice has only the read-only `len` as a field, so `replace(&mut s.x, _)` has no place to replace. kills src/check/raw.rs:80:34 `if f == "len"`→`true` and src/check/raw.rs:80:36 `==`→`!=`, which would type `s.x` as `usize` and let `replace` accept it.
//~ ERROR W-Type @4
fn f(s: &mut Slice[_] Int) -> Unit { replace(&mut s.x, 1usize); }
fn main() -> Int { 0 }
