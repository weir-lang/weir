// corpus.md §5.K.17 R-answer-fixed-fresh-queue-dup ❌ W-Type

// As R-answer-fresh-queue-body with `f.fatal(r)`, which fixes the answer type to `Str`: the clauses are then typed at `Str`, where `let s = r; let t = r;` copies, and the fresh `queue()` body must be a `Str` (W-Type at the body, decision 285). Object-liveness monitor.
//~ ERROR W-Type @9
//~ UNCHECKED violation object-liveness
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); let s = r; let t = r; f.fatal(r) } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    let q: Queue[Int, once] = with h = Twice[f, al] {
        h.a();
        queue()
    };
    drop_empty(q)
}
