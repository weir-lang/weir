// corpus.md §5.K.207 R-escape-reborrow-param-field ❌ R-Escape: a reborrow through a field of a parameter of a struct type, a borrow of what the field points to, is handed out
// `&mut *x.m` is made through `x`, which ends with the call, as `&mut *m` through a parameter `m` is not. (decision 16710).
//~ ERROR R-Escape @5
struct M: forget { m: &mut Int }
fn f(x: M) -> &mut Int { &mut *x.m }
fn main() -> Int { let n = 1; let r = f(M { m: &mut n }); *r }
