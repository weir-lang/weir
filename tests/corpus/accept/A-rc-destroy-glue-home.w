// corpus.md §5.K.90 A-rc-destroy-glue-home ✅ R-DropRow clause 9: `destroy[fr]` of an arena `Rc` gives its payload's `Free[home]` the arena owner's `free`, not the heap `fr`
// Was R-Home while `caps` went positionally to the payload's own `drop` through the cell (decision 775); `fr` serves another region, so the pool skips it (decision 2160).
//~ OUTCOME value 1
//~ TRACE A
struct P: forget copy { x: Int }
struct A: destruct { b: Box[home] P } drop[f: Free[home]] { event("A") }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a { rc[a.alloc](A { b: new[a.alloc] P { x: 1 } }) };
    destroy[fr] r;
    destroy a;
    1
}
