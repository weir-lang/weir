// corpus.md §5.K.40 A-glue-nested-home-arena-owner ✅ R-DropRow: destroying `Out[a]` runs the glue of its field `In[home]` at `a`, whose `Free` the owner of `a` serves
// The holder's region rehomes the glue of what it holds (`rehome_glue`, decision 552). Value 0. (kills `src/check/drops.rs:48:14: replace == with != in rehome_glue`: `In`'s glue would keep `home`, which no capability serves)
//~ OUTCOME value 0
struct P: forget { n: Int }
struct In: destruct { p: Ptr[home] P } drop[f: Free[home]] { unsafe { free_raw[f](self.p, 1usize) } }
struct Out: destruct { i: In[home] }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let o: Out[a] = Out { i: unsafe { In { p: alloc_raw<P>[a.alloc](1usize) } } };
        destroy o;
    };
    0
}
