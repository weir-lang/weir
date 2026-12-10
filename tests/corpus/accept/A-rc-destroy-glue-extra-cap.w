// corpus.md §5.K.90 A-rc-destroy-glue-extra-cap ✅ R-DropRow clause 9: `destroy[c, fr]` of an `Rc` looks each capability its payload's glue needs up in `caps`, so a capability no glue takes is unused, not an arity error
// Was W-Arity while `caps` went positionally to the payload's own `drop` through the cell (decision 775); `G`'s `c: Cell` takes `c`, and `fr` frees the cell (decision 2160).
//~ OUTCOME value 1
//~ TRACE five
effect Cell { tail op get() -> Int; }
handler Five for Cell { tail get() { 5 } }
struct G: destruct { n: Int } drop[c: Cell] { if c.get() == 5 { event("five") } else { event("other") } }
fn main[al: Alloc, fr: Free]() -> Int {
    with c = Five {
        let r = rc[al](G { n: 1 });
        destroy[c, fr] r;
        1
    }
}
