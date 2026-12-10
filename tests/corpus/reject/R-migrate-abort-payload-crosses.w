// corpus.md §5.O.8 R-migrate-abort-payload-crosses ❌ R-Migrate: a `raise` op performed after the body suspended on `WorkStealing` carries an `Rc` made on the moved thread out past the `with` to its outer handler (decision 13651; review probe r3.w)

//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
effect T { raise op t(x: Rc[heap] Int) -> Unit; }
handler Tk[fr: Free[heap]] for T { raise t(x: Rc[heap] Int) { let v = *x; destroy x; v } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with t = Tk[fr] {
        with io = WorkStealing { io.readable(); t.t(rc[al](1)); 0 }
    }
}
