// corpus.md §5.K.17 R-answer-fixed-fresh-queue ❌ W-Type

// `r = "done"` uses the `with`'s value `R` as a `Str`, which fixes `Twice`'s answer type; the body's fresh `queue()` is a `Queue`, which `Str` does not admit (W-Type at the body, decision 285). Unchecked, the clause overwrites the queue the resumed body returns. Linear monitor.
//~ ERROR W-Type @9
//~ UNCHECKED violation linear
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); r = "done"; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    let q: Queue[Int, once] = with h = Twice[f, al] {
        h.a();
        queue()
    };
    drop_empty(q)
}
