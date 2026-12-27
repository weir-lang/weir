// corpus.md §5.K.207 A-store-replace-whole-param ✅ `replace` of a parameter whole, by a struct that holds an `&mut` the caller lent
// A local that is replaced whole is written alone: no borrow of it is stored. (decision 16728).
//~ OUTCOME value 1
struct W: forget { q: &mut &Int, j: Int }
fn f(x: W, y: &mut &Int) -> Int { let o = replace(&mut x, W { q: y, j: 1 }); x.j }
fn main() -> Int { let a = 1; let b = 2; let p = &a; let q = &b; f(W { q: &mut p, j: 0 }, &mut q) }
