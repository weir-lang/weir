// corpus.md §5.S.2 R-handle-mut-gen-get-copy-out ❌ W-Type, R-Loan: `gen_get` copies a `C { r: &mut n }` out of a `Gen` node, twice: `s` reborrows the first copy's `&mut` and the second writes beside it (hunt d01)
// `gen_get` of a value reaching an `&mut` out of a `Gen` node is a copy-out (decision 82, K1; decision 7713): W-Type at the copies. R-Loan also stops it at the second `gen_get`, by clause 14's use-ends rule. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-gen-get-int-payload.
//~ ERROR R-Loan @8
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct C: forget copy { r: &mut Int }
handler CP for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc]() -> Int { let n = 0; let p = pool[al](); let g = gen_new(p, C { r: &mut n }); let v = with pa = CP { let c0: C = gen_get[pa](g); let s = &*c0.r; let c: C = gen_get[pa](g); *c.r = 5; *s }; destroy p; v }
