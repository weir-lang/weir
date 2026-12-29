// corpus.md §5.K.17 A-loan-guard-writes-beside-what-a-with-answers ✅ the same, where the guard writes another place (decision 17061)
//~ OUTCOME value 1
effect Get { tail op get() -> &Int; }
handler O(r: &Int) for Get { tail get() { self.r } }
effect F { raise op f() -> !; }
handler I[up: Get] for F { raise f() { up.get() } }
fn main() -> Int { let x = 1; let y = 3; with o = O(&x) { let p = with i = I[o] { { i.f() } on_abort { y = 9 } }; *p } }
