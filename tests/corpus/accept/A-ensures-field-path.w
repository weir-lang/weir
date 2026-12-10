// corpus.md §5.W.3 A-ensures-field-path ✅ R-EnsureFact: `mk` declares facts of fields of its struct result (`result.hi <= n`, `result.lo <= result.hi`), established through the struct literal's fields; `let s = mk(9)` binds `s.hi` to the ghost the atoms bound, so `s.hi` indexes a 10-element array
// A result path is a field path of the result type ending at an integer field; each one the atoms name gets one fresh ghost term at each call.
//~ OUTCOME value 3
struct Sp: forget copy { lo: usize, hi: usize }
fn mk(n: usize) -> Sp ensures result.hi <= n, result.lo <= result.hi {
    Sp { lo: 0usize, hi: n }
}
fn main() -> usize {
    let a = array_repeat(3usize, 10usize);
    let s = mk(9usize);
    array_get(&a, s.hi)
}
