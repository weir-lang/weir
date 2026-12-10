// corpus.md §5.W.3 A-ensures-payload-unit-variant ✅ R-EnsureFact: `find` returns the unit variant `Miss` written bare and `gfind` the generic one written `Miss2<usize>()`; neither is `At`, so neither owes the guarded atom (clause 5), and each caller's `At` arm indexes by the payload
// A unit variant has no payload, so it is never a guard's one-payload variant, however it is written.
//~ OUTCOME value 14
use std::slice::{get as slice_get};
enum Hit: forget copy { At(usize), Miss }
enum Hit2<T>: forget copy { At2(T), Miss2 }
fn find(b: &Slice[_] u8) -> Hit ensures At(i) => i < b.len {
    if 1usize < b.len { At(1usize) } else { Miss }
}
fn gfind(b: &Slice[_] u8) -> Hit2<usize> ensures At2(i) => i < b.len {
    if 1usize < b.len { At2<usize>(1usize) } else { Miss2<usize>() }
}
fn main() -> u8 {
    let a = array_repeat(7u8, 4usize);
    let s = array_view(&a);
    let x = match find(s) { At(i) => slice_get<u8>(s, i), Miss => 0u8 };
    let y = match gfind(s) { At2(i) => slice_get<u8>(s, i), Miss2 => 0u8 };
    x +% y
}
