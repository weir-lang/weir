// corpus.md §5.K.207 A-escape-field-own-reborrow ✅ a field of a parameter is set to a reborrow of what it points to, and the parameter is handed out
// What was taken through the holder is the holder's again (decision 16710).
//~ OUTCOME value 4
struct M: forget { m: &mut Int, k: Int }
fn f(x: M) -> M { x.m = &mut *x.m; x }
fn main() -> Int { let n = 4; let r = f(M { m: &mut n, k: 1 }); *r.m }
