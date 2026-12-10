// corpus.md §5.W.9 R-slice-len-write-kills-fact ❌ R-EntryFact, W-Type: a write to a slice's `len` kills the `i < s.len` fact it would prove
// The rejected write still invalidates `s.len`, so the `2 < s.len` fact no longer discharges `slice_get`'s entry requirement. kills src/check/raw.rs:80:34 `if f == "len"`→`false` and src/check/raw.rs:80:36 `==`→`!=`, which would not type `s.len` as `usize`, so the write would not kill the fact.
//~ ERROR W-Type @9
//~ ERROR R-EntryFact @10
//~ ERROR W-Type @10
use std::slice::{get as slice_get};
fn f(s: &mut Slice[_] Int) -> Int {
    if 2usize < s.len {
        replace(&mut s.len, 1usize);
        slice_get<Int>(s, 2usize)
    } else { 0 }
}
fn main() -> Int { 0 }
