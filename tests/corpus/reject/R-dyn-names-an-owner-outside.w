// corpus.md §5.K.207 R-dyn-names-an-owner-outside ❌ R-Dyn: a boxed closure opens an arena from outside it, allocates by its `alloc`, or names it to `alloc_ref`
// Found by selfhost/fuzz (7204585, 7227454, 7235427): the self-hosted check took only a local that is read for a capture.
//~ ERROR R-Dyn @8
//~ ERROR R-Dyn @13
//~ ERROR R-Dyn @20
//~ UNCHECKED violation object-liveness
fn opens[al: Alloc](a: Arena) -> Box[_] dyn fn() -> Int {
    let f = dyn[al] || -> Int { with a { () }; 1 };
    destroy a;
    f
}
fn takes[al: Alloc](a: Arena) -> Unit { with a {
        let f = dyn[al] || -> Int { let p = alloc_raw<Int>[a.alloc](1usize); 1 };
        f();
        destroy f
    };
    destroy a
}
fn names[al: Alloc](a: Arena) -> Unit {
    let f = dyn[al] || -> Int { let b = alloc_ref(a, 1); 1 };
    f();
    destroy f;
    destroy a
}
fn main[al: Alloc, fr: Free]() -> Unit {
    let f = opens[al](arena[al]());
    f();
    destroy f;
    takes[al](arena[al]());
    names[al](arena[al]())
}
