// corpus.md §5.K.30 R-escape-undeclared-param-shape ❌ R-Escape, R-HandOut: a result declared `&{a}` that borrows into the payload of what `b` points to is told of the undeclared borrow alone, at a function's tail, its `return`, two hops behind `b`, and a clause's `return`
// R-ShapeStable clause 6 would tell the same borrow a second time: the variant node it reaches is that of the storage R-Escape clause 12 (R-HandOut clause 5) refuses. Unchecked, `*r` reads the payload after `o = None` (shape).
//~ ERROR R-Escape @9
//~ ERROR R-Escape @10
//~ ERROR R-Escape @11
//~ ERROR R-HandOut @13
//~ UNCHECKED violation shape
struct OH: forget { o: &Option<Int> }
fn tail(a: &Int, b: &Option<Int>) -> &{a} Int { match &*b { Some(v) => v, None => a } }
fn early(a: &Int, b: &Option<Int>) -> &{a} Int { match &*b { Some(v) => { return v }, None => {} }; a }
fn hops(a: &Int, b: &OH) -> &{a} Int { let o = (*b).o; match &*o { Some(v) => v, None => a } }
effect Get { tail op get(b: &Option<Int>, d: &Int) -> &{d} Int; }
handler G for Get { tail get(b: &Option<Int>, d: &Int) { match &*b { Some(v) => { return v }, None => {} }; d } }
fn main() -> Int {
    let o = Some<Int>(3);
    let z = 7;
    let r = tail(&z, &o);
    o = None<Int>;
    *r
}
