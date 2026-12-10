// corpus.md §5.T R-shape-guard-move-then-use ❌ R-Escape
// The guarded expression makes `r` borrow `e`'s payload; the guard moves `e` out, then writes through `r` (decision 319; found by the 30 s run on A-shape-guard-write-other-use).
//~ ERROR R-Escape @35
//~ UNCHECKED violation object-liveness
struct N: forget {
    x: Int,
}

enum E: forget {
    Full(N),
    Empty,
}

handler Catch for Throw {
    raise throw(m: Str) { () }
}

fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let o = Full(N { x: 2 });
    let r = &mut d.x;
    with c = Catch {
        {
            match &mut e {
                Full(p) => {
                    r = &mut p.x;
                    ()
                },
                Empty => (),
            };
            c.throw("x")
        } on_abort {
            o = e;
            *r = 5;
        }
    };
    0
}
