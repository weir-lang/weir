// corpus.md §5.M.5 A-ref-deref-copy-struct ✅ `*r` of a `Ref[a]` to a `copy` struct reads the whole object out of the region (value 1)


//~ OUTCOME value 1
struct P: forget copy { x: Int }
fn main[al: Alloc]() -> Int { let a = arena[al](); let r = alloc_ref(a, P { x: 1 }); let p = *r; p.x }
