// corpus.md §5.S.4 A-loan-operand-through-holder ✅ value 9: R-loan-operand-through-holder's neighbours: the operand's own loan outlives the call, so what `pick` hands back of `z.b` is read after `p.a` is written, where `z` is not (decision 16730)
//~ OUTCOME value 9
struct Pair: forget { a: Int, b: Int }
fn pick(x: &mut Int, y: &Int) -> &{y} Int { *x = 5; y }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    let z = &p;
    let r = pick(&mut p.a, &z.b);
    *r +% p.a +% p.b
}
