// corpus.md §5.W.18 A-dyn-param-shadows-box ✅ R-Dyn: a box a `dyn` literal's parameter shadows stays the enclosing code's (value 8)
// R-dyn-param-shadows-box's neighbour: `g` is the literal's parameter, so the outer box `g` is no capture and is called and destroyed after (decision 737). Before, the checker moved it into `f`, and both later uses were W-Move.
//~ OUTCOME value 8
fn main[al: Alloc]() -> Int {
    let g = dyn[al] |x: Int| -> Int { x +% 1 };
    let f = dyn[al] |g: Int| -> Int { g *% 2 };
    let r = f(3) +% g(1);
    destroy f;
    destroy g;
    r
}
