// corpus.md §5.M.1 R-unknown-names ❌ W-Name

// Unknown function, op, struct, value, region owner and handler-free `self`.
//~ ERROR W-Name @12
//~ ERROR W-Name @13
//~ ERROR W-Name @14
//~ ERROR W-Name @15
//~ ERROR W-Name @16
//~ ERROR W-Name @17
//~ UNCHECKED ill-formed
fn main[t: Throw]() -> Int {
    let a = foo();
    t.nope();
    let b = Q { x: 1 };
    let c = &zz;
    with yy { () };
    self.n
}
