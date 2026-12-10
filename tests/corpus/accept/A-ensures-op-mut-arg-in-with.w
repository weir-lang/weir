// corpus.md §5.W.3 A-ensures-op-mut-arg-in-with ✅ R-EnsureFact: A-ensures-op-mut-arg's perform written in `main`'s `with` body, the `&mut v` argument a local of the body's caller
// The perform's `&mut` argument is transient wherever the perform is written (clauses 3, 7).
//~ OUTCOME value 1
struct V: forget copy { len: usize }
effect Count { tail op count(v: &mut V) -> usize ensures result <= v.len; }
handler H for Count { tail count(x: &mut V) { let r = x.len; x.len = 100usize; r } }
fn main() -> u8 {
    let a = array_repeat(1u8, 5usize);
    let v = V { len: 4usize };
    if v.len <= 4usize { with c = H { let r = c.count(&mut v); array_get(&a, r) } } else { 0u8 }
}
