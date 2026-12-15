// corpus.md §5.K.155 A-loan-backing-in-view-nested-owner ✅ R-loan-backing-mixed-owner's neighbour: a clause holding a borrow of its Δ_inst `p`'s state allocates through an arena over an arena it made itself, whose backings it sees
// Decision 3180 (mutation pass): an owner local the code made is no owner it was handed, though its type may hold one, so `z`'s allocation runs only backings in view, which enter no instance, and `K`'s loan of `p` needs no `p: shared`. Value 1.
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
effect Use { tail op u() -> Int; }
handler K[p: Peek, al: Alloc, fr: Free] for Use {
    tail u() {
        let q = p.peek();
        let y = arena[al]();
        with y { let z = arena[y.alloc](); with z { let b = rc[z.alloc](5); destroy[fr] b } };
        *q
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    with p = P(1, 0) { with k = K[p, al, fr] { k.u() } }
}
