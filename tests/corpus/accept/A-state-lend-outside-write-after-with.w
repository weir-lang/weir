// corpus.md §5.S.2 A-state-lend-outside-write-after-with ✅ value 5: the instance built from `r = &mut n`; `*r = 5` after the `with` ends, then `n` read
// R-state-lend-outside-mut-write-under-result's neighbour: the result's loan ends with the `with`.
//~ OUTCOME value 1
effect Pk2 { tail op peek() -> &Int; }
handler HI(mut h: &mut Int) for Pk2 { tail peek() { &*self.h } }
fn main() -> Int { let n = 1; let r = &mut n; let v = with a = HI(r) { let p = a.peek(); *p }; *r = 5; v }
