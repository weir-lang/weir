// corpus.md §5.W A-lit-handler-state-width ✅ R-IntLit
// An unsuffixed literal assigned to a `u8` field of handler state takes the field's width, as it does for a local's field.
//~ OUTCOME value 200
effect Count { tail op next() -> u8; }
handler Counter(mut n: u8) for Count { tail next() { self.n = 200; self.n } }
fn main() -> u8 { with c = Counter(0u8) { c.next() } }
