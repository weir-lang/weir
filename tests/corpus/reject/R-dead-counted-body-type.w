// corpus.md §5.K.68 R-dead-counted-body-type ❌ W-Type: an `Int` local given a `Str` in the body of a counted `for`, and of a `par`, on a path that has ended
// The body of a `loop` there was checked and these were not (decision 15976): the program was accepted, and where only the check knows the path dead (`f`), `weir build` handed clang IR of the wrong type.
//~ ERROR W-Type @8
//~ ERROR W-Type @12
//~ ERROR W-Type @14
fn f(v: Bool) -> Int {
    if (if v { false } else { false }) {
        for i in 0..2 { let x: Int = "s"; () }
    } else {
        ()
    };
    return 3; for i in 0..2 { let x: Int = "s"; () }; 4
}
effect Q { tail op q() -> Int; } handler Par[th: Threads] for Q shared cross { tail q() { return 3; par[th] i in 0..2 { let x: Int = "s"; () }; 4 } }
fn main[th: Threads]() -> Int { let a = f(coin()); with p = Par[th] { p.q() } }
