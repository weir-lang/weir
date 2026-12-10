// corpus.md §5.K.60 A-clause-after-resume-inst-alloc-backing ✅ R-Owner: a clause's code after a non-tail `resume` that allocates through a Δ_inst `Alloc` supplied as an arena's `alloc` runs the arena's backing at the `with`
// `kick`'s clause resumes the body to its end, then allocates through `al`, which the `with` supplies as `r.alloc`: the arena takes a chunk from `main`'s `al` at the `with`'s exit, where the clause's code after `resume` runs (R-Owner clause 10, R-Escape clause 9). The check enters the instance's backings at every exit of a `with` whose clauses run code there, as it does at a perform of the op (decisions 721, 722, 839). Trace `body`, `after`.
//~ OUTCOME value ()
//~ TRACE body, after
effect Park {
    once op kick() -> Unit;
}

handler H[al: Alloc](mut n: Int) for Park {
    once kick() cont k {
        resume k(());
        let p = alloc_raw<&Int>[al](1usize);
        event("after")
    }
}

fn main[al: Alloc]() -> Unit {
    let r = arena[al]();
    with r {
        with p = H[r.alloc](0) {
            p.kick();
            event("body")
        }
    }
}
