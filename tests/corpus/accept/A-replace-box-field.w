// corpus.md §5.W.7 A-replace-box-field ✅ `replace` swaps a box held in a field reached through `&mut`, and returns the old one
// W-ExplicitDrop forbids `h.b = …` over a box; `replace` hands the old box back, which `swap_in`'s caller destroys, and the glue order shows in the trace.
//~ OUTCOME value 1
//~ TRACE old, new
struct C: destruct { v: Int } drop { event(if self.v == 2 { "old" } else { "new" }) }
struct H: destruct { b: Box[heap] C }
fn swap_in[al: Alloc[heap]](h: &mut H) -> Box[heap] C {
    replace(&mut h.b, new[al] C { v: 1 })
}
fn main[al: Alloc, f: Free]() -> Int {
    let h = H { b: new[al] C { v: 2 } };
    let old = swap_in[al](&mut h);
    destroy old;
    let r = h.b.v;
    destroy h;
    r
}
