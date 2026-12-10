// corpus.md §5.O.2 A-resume-value-frame-borrow ✅ R-Escape

// `once pick(x: &Int) cont k { resume k(x) }`: a clause resumes its own continuation with a borrow parameter, which points into the frame the body runs on (value 5).
//~ OUTCOME value 5
effect P { once op pick(x: &Int) -> &Int; }
handler H for P { once pick(x: &Int) cont k { resume k(x) } }
fn main() -> Int { let z = 5; with h = H { let r = h.pick(&z); *r } }
