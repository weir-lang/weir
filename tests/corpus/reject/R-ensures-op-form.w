// corpus.md §5.W.3 R-ensures-op-form ❌ W-Name: a `tail` op's `ensures` atom names `c`, no parameter of the op; reported once, at the op, though a handler serves it
// An op's atoms are judged at its declaration (clauses 1, 7), and a clause owes only the well-formed ones.
//~ ERROR W-Name @4
effect Count { tail op count(b: &Slice[_] u8) -> usize ensures result <= c.len; }
handler Whole for Count { tail count(x: &Slice[_] u8) { x.len } }
fn main() -> usize {
    let a = array_repeat(5u8, 8usize);
    with c = Whole { c.count(array_view(&a)) }
}
