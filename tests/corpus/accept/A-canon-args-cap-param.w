// corpus.md §5.W.17 A-canon-args-cap-param ✅ R-Escape, R-Loan: a perform through a capability parameter crosses no arguments when its op declares no `keep` parameter

// Through a capability parameter `e: Eq<T>` the handler is unknown, but `eq` declares no `keep` parameter, so no handler's clause may store one argument through another (R-HandOut clause 4) and its `Bool` result borrows nothing: after `e.eq(a, b)`, `*a` does not reach `*b`, and the second perform hands on no writer (formerly R-Spawn and R-Loan, the conservative boundary of decision 503; decision 647). Installing `canon Eq<T>` is A-canon-args-not-crossed. Value 1.
//~ OUTCOME value 1
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
// --- case ---
fn twice<T>[e: Eq<T>](a: &T, b: &T) -> Bool { let x = e.eq(a, b); e.eq(a, b) }
fn main() -> Int { let i = 1; let same = with e = canon Eq<Int> { twice<Int>[e](&i, &i) }; if same { 1 } else { 0 } }
