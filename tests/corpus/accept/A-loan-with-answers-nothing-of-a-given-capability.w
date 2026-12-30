// corpus.md §5.K.17 A-loan-with-answers-nothing-of-a-given-capability ✅ the same, but the clause answers a borrow of a constant: it holds nothing of what the capability lends (decision 17061)
//~ OUTCOME value 0
effect Get { tail op get() -> &Int; }
handler O(r: &Int) for Get { tail get() { self.r } }
effect F { raise op f() -> !; }
handler I2[up: Get] for F { raise f() { let q = up.get(); &0 } }
fn main() -> Int { let x = 1; with o = O(&x) { let p = with i = I2[o] { i.f() }; x = 9; *p } }
