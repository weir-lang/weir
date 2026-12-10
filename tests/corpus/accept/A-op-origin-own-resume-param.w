// corpus.md §5.K.33 A-op-origin-own-resume-param ✅ R-Escape: a clause hands back its declared borrow parameter, through its own continuation or as a `tail` value
// (bug: the declared-origin check allowed the parameter's referent but not the perform site's frame that referent depends on, so `resume k(x)` and `tail peek(x: &Int) { x }` under `-> &{x} Int` were rejected as borrowing `pick(..)`/`peek(..)`; core.md R-HandOut clause 2 lets both borrow the frame) `r` borrows only what `&z` borrows, so it outlives the `with`. Value 5.
//~ OUTCOME value 5
effect P { once op pick(x: &Int) -> &{x} Int; tail op peek(x: &Int) -> &{x} Int; }
handler H for P { once pick(x: &Int) cont k { resume k(x) } tail peek(x: &Int) { x } }
fn main() -> Int { let z = 5; let r = with h = H { let s = h.peek(&z); h.pick(s) }; *r }
