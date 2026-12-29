// corpus.md §5.K.17 R-migrate-abort-before-suspend-in-loop ❌ R-Migrate: an abort written before the only op that suspends, in a loop: the next turn takes it after (R-Migrate clause 4, decision 17056)
//~ ERROR R-Migrate @20
//~ UNCHECKED violation migration
effect Fails {
    raise op fail(x: Rc[heap] Int) -> Unit;
}
handler Reads[fr: Free[heap]] for Fails {
    raise fail(x: Rc[heap] Int) {
        let v = *x;
        destroy x;
        v
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    with f = Reads[fr] {
        with io = WorkStealing {
            let i = 0;
            loop {
                if i == 1 {
                    f.fail(rc[al](1))
                } else {
                    ()
                };
                i = i +% 1;
                io.readable()
            };
            0
        }
    }
}
