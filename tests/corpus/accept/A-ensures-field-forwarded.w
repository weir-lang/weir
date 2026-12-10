// corpus.md §5.W.3 A-ensures-field-forwarded ✅ R-EnsureFact: `outer` returns `inner(n)`, a struct-valued call whose own `ensures` bounds `result.hi`; the returned call's `result.hi` is that ghost, so `outer`'s same atom holds
// A returned value stands for `result` as an argument does for its parameter, and a call's result path its facts name is a value of the fragment (R-EnsureFact clauses 2, 4).
//~ OUTCOME value 3
struct Sp: forget copy { lo: usize, hi: usize }
fn inner(n: usize) -> Sp ensures result.hi < 8 { if n < 8usize { Sp { lo: 0usize, hi: n } } else { Sp { lo: 0usize, hi: 7usize } } }
fn outer(n: usize) -> Sp ensures result.hi < 8 { inner(n) }
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let s = outer(40usize);
    array_get(&a, s.hi)
}
