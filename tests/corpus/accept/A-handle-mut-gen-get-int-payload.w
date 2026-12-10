// corpus.md §5.S.2 A-handle-mut-gen-get-int-payload ✅ value 7: R-handle-mut-gen-get-copy-out's neighbour, `gen_get` copying a `C { v: Int }` out of a `Gen` node written in place after
// A copy that reaches no `&mut` is a plain copy (decision 82; decision 7713). Value 2 + 5.
//~ OUTCOME value 7
struct C: forget copy { v: Int }
handler CP for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc]() -> Int { let p = pool[al](); let g = gen_new(p, C { v: 2 }); let v = with pa = CP { let c: C = gen_get[pa](g); (*[pa] g).v = 5; c.v +% (*[pa] g).v }; destroy p; v }
