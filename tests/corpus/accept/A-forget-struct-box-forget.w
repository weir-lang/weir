// corpus.md §5.O.3 A-forget-struct-box-forget ✅ R-Forget

// `forget w` gives the box up with `w`, so `a`'s release does not count it (value 1). `forget w` gives the box up with it: a leak, not an implicit drop, so `a`'s release does not count it.
//~ OUTCOME value 1
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } };
    forget w;
    1
}
