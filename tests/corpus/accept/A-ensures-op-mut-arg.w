// corpus.md §5.W.3 A-ensures-op-mut-arg ✅ R-EnsureFact: a `tail` op over `&mut V` declares `result <= v.len`; the clause returns the entry length and then writes the field, and the function performing it with `&mut v` indexes a 5-element array by the count under `v.len <= 4`
// A perform handed `&mut v` for a parameter the clause cannot keep writes `v` only while it runs, as a call does, so the atom holds over `v.len`'s value at the perform, which the facts bound (clauses 3, 7).
//~ OUTCOME value 1
struct V: forget copy { len: usize }
effect Count { tail op count(v: &mut V) -> usize ensures result <= v.len; }
handler H for Count { tail count(x: &mut V) { let r = x.len; x.len = 100usize; r } }
fn g[c: Count](a: &Array[5] u8) -> u8 {
    let v = V { len: 4usize };
    if v.len <= 4usize { let r = c.count(&mut v); array_get(a, r) } else { 0u8 }
}
fn main() -> u8 {
    let a = array_repeat(1u8, 5usize);
    with c = H { g[c](&a) }
}
