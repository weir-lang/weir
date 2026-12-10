// corpus.md §5.G R-glue-recursive-field-diverges ❌ R-Residual: destroying a `Buf<List>` runs `List`'s glue, which destroys the `List` its field boxes: a call-graph cycle, `diverge` (decision 871)
// The boundary of decision 871: drop glue reaches its own struct's glue through what its fields name, so a recursive type's glue lies on a cycle, and the `Buf` holding such values destroys them where the alias excludes `diverge`.
//~ ERROR R-Residual @12
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
limit nodiv = names only {Free} ground {};
struct List: destruct { v: Int, next: Option<Box[home] List> } drop[f: Free[home]] {
    match self.next {
        Some(b) => destroy[f] b,
        None => (),
    }
}
fn drop_lists<r: region>[f: Free[r]](v: Buf<List[r]>[r]) -> Unit within nodiv { destroy[f] v }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let v = buf_with_capacity<List[a]>[a.alloc](1usize);
        drop_lists[a.free](v);
    };
    7
}
