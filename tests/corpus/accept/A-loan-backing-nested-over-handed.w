// corpus.md §5.K.155 A-loan-backing-nested-over-handed ✅ an arena made over the region of an arena the code was handed allocates, in a function, a clause and a closure: the handed arena's backing runs a clause for the code there
// Decision 3252 (control conformance, found by mutation: `WEIR_MUT_SEED=20261104`, `WEIR_MUT_ONLY=A-loan-backing,R-loan-backing`, mutants 82222, 324141, 534784 and five like them). The run attributes the backing's clause to the point that allocates through the nested arena, whose owner was made there; the check met the unseen backing's loans there but entered no backing, so `explore --conform` named the point `unconformed[backing]` (value 3).
//~ OUTCOME value 3
handler Tr[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn nested(x: Arena) -> Int {
    with x { let z = arena[x.alloc](); with z { let b = rc[z.alloc](5); destroy b }; destroy z };
    destroy x;
    1
}
effect Use { tail op u(x: Arena) -> Int; }
handler KN for Use {
    tail u(x: Arena) {
        with x { let z = arena[x.alloc](); with z { let b = rc[z.alloc](5); destroy b }; destroy z };
        destroy x;
        1
    }
}
fn closure(x: Arena) -> Int {
    let f = |y: Arena| -> Int {
        with y { let z = arena[y.alloc](); with z { let b = rc[z.alloc](5); destroy b }; destroy z };
        destroy y;
        1
    };
    f(x)
}
fn main[al: Alloc]() -> Int {
    with t = Tr[al] {
        let n1 = nested(arena[t]());
        let n2 = with k = KN { k.u(arena[t]()) };
        let n3 = closure(arena[t]());
        n1 +% n2 +% n3
    }
}
