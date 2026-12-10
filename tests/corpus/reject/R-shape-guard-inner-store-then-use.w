// corpus.md §5.T R-shape-guard-inner-store-then-use ❌ R-Escape
// An inner guard stores a payload borrow of a block local `e` into `r`; the outer guard runs after that block ended and writes through `r` (decision 319; found by the restricted run on A-shape-guard-write-other-use).
//~ ERROR R-Escape @24
//~ UNCHECKED violation borrow-liveness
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
    let d = N { x: 0 };
    let r = &mut d.x;
    with c = Catch {
        {
            let e = Full(N { x: 1 });
            c.throw("x") on_abort {
                match &mut e {
                    Full(p) => {
                        r = &mut p.x;
                        ()
                    },
                    Empty => (),
                };
            }
        } on_abort {
            *r = 5;
        }
    };
    0
}
