// corpus.md §5.K.17 R-bound-clause-installs-its-own-handler-in-a-closure ❌ R-Bound: a clause that aborts past its `resume` installs its own handler in a closure it runs while it holds a value: what the inner one lets past is asked once (decision 16992)
//~ ERROR R-Bound @17
//~ UNCHECKED outcome
effect Q { once op a() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler Done[e: Throw, al: Alloc, fr: Free] for Q {
    once a() cont k {
        let r = resume k(());
        let b = rc[al](5);
        let g = || -> Int { with h = Done[e, al, fr] { h.a(); 1 } };
        let n = g();
        destroy b;
        destroy r;
        e.throw("x")
    }
}
fn go[al: Alloc, fr: Free]() -> Int { with c = Catch { with h = Done[c, al, fr] { h.a(); 5 } } }
fn main[al: Alloc, fr: Free]() -> Int { if coin() { go[al, fr]() } else { 1 } }
