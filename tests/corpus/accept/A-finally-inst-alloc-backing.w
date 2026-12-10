// corpus.md §5.K.60 A-finally-inst-alloc-backing ✅ R-Owner: a `finally` that allocates through a Δ_inst `Alloc` supplied as an arena's `alloc` runs the arena's backing at the `with`
// `H`'s `finally` allocates through `al`, which the `with` supplies as `r.alloc`: the arena takes a chunk from `main`'s `al` while the `finally` runs, at the `with` (R-Owner clause 10). The check enters `r`'s backing there: a `finally`'s effect at its `with` carries the backings of the capabilities it enters, as a perform of them does (decisions 721, 722, 839). Trace `body`, `fin`.
//~ OUTCOME value ()
//~ TRACE body, fin
effect Park {
    once op wait() -> Unit;
}

handler H[al: Alloc](mut n: Int) for Park shared {
    once wait() cont k { resume k(()) }
    finally {
        let p = alloc_raw<&Int>[al](1usize);
        event("fin")
    }
}

fn main[al: Alloc]() -> Unit {
    let r = arena[al]();
    with r {
        with p = H[r.alloc](0) { event("body") }
    }
}
