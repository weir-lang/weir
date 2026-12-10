// corpus.md §5.W.3 A-ensures-field-path-sibling ✅ R-EnsureFact: `result.hi` names the integer field `hi` of a result whose first field is a `Bool`; the path is typed by the field it names, so the atom is well formed and the caller indexes an 8-element array with `p.hi`
// Pins `result_path_ty`'s field lookup by name: a lookup that took another field would type `result.hi` as `Bool` and refuse the atom (W-Type).
//~ OUTCOME value 3
struct P: forget copy { ok: Bool, hi: usize }
fn f(x: usize) -> P ensures result.hi < 8 {
    if x < 8usize { P { ok: true, hi: x } } else { P { ok: false, hi: 7usize } }
}
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let p = f(30usize);
    array_get(&a, p.hi)
}
