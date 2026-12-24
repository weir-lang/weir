// corpus.md §5.K.34 A-gen-field-shared-unique ✅ R-gen-field-unique-reborrow's neighbour: past an `&` a node holds, an `&mut` is a shared borrow for as long as the node's value may reach it, so a borrow of its target outlives the node
//~ OUTCOME value 14
struct S: forget copy { m: &&mut Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 7;
    let m = &mut n;
    let p = pool[al]();
    let g = gen_new(p, S { m: &m });
    let r = &**(*[pn] g).m;
    let gone = gen_free[pn](p, g);
    let a = *r +% **gone.m;
    destroy p;
    a
}
