// corpus.md §5.W.18 A-dyn-arena ✅ R-Dyn: `dyn` boxes in an arena; the outer one captures the inner one, and the arena frees both (value 13)

// A box allocated through `a.alloc` lives in the arena; `destroy g` releases nothing beyond the arena's own release (R-DropRow: `free⟨a⟩` is the arena's).
//~ OUTCOME value 13
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let k = 3;
        let f = dyn[a.alloc] |x: Int| -> Int { x *% k };
        let g = dyn[a.alloc] |x: Int| -> Int { f(x) +% 1 };
        let r = g(4);
        destroy g;
        r
    }
}
