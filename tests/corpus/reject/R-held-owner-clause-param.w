// corpus.md §5.K.4 R-held-owner-clause-param ❌ R-Escape: a `raise` clause, and a `once` clause after its `resume`, drop a parameter holding an arena once the perform site is gone
// As they drop a bare arena (decisions 15980, 15985). The `once` clause that destroys it before its `resume` is accepted. Static only.
//~ ERROR R-Escape @9
//~ ERROR R-Escape @11
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
effect R { raise op r(h: Op) -> !; }
handler Hr for R { raise r(h: Op) { h.n } }
effect O { once op o(h: Op) -> Unit; }
handler Ho for O { once o(h: Op) cont k { resume k(()) } }
handler Hd for O { once o(h: Op) cont k { destroy h; resume k(()) } }
fn main[al: Alloc]() -> Int {
    let a = with k = Hr { k.r(Op { a: mk[al](), n: 3 }) };
    let b = with k = Ho { k.o(Op { a: mk[al](), n: 3 }); 1 };
    let c = with k = Hd { k.o(Op { a: mk[al](), n: 3 }); 1 };
    a +% b +% c
}
