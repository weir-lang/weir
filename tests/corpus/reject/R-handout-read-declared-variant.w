// corpus.md §5.W.17 R-handout-read-declared-variant ❌ R-HandOut: a clause declared `-> &{d} Int` hands out a borrow into the `Some` payload of what `*h` holds, read out of `*h` (R-ShapeStable clause 6, R-HandOut clause 6; decision 6930)
// The value reaches the variant node of `o`, storage `h` reaches, which the declaration does not name, so no caller ties it (R-ShapeStable clause 7); it is told as the undeclared borrow (decision 16756). Unchecked, `*r` reads the payload after `o = None` (shape).
//~ ERROR R-HandOut @8
//~ UNCHECKED violation shape
struct OH: forget { o: &Option<Int> }
effect Get { tail op get(h: &OH, d: &Int) -> &{d} Int; }
handler G for Get {
    tail get(h: &OH, d: &Int) { let o = (*h).o; match &*o { Some(v) => v, None => d } }
}
fn main() -> Int {
    let o = Some<Int>(3);
    let z = 7;
    let r = with g = G { let h = OH { o: &o }; g.get(&h, &z) };
    o = None<Int>;
    *r
}
