// corpus.md §5.L.1 R-recover-dead-owner ❌ R-Owner

// `destroy a; let b = new[a.alloc] P { x: v }; let r = b.x; forget b; r` in `fn main() -> Int`: only the dead owner is reported; the failed `new` has the error type, so `b.x` and the `Int` result raise nothing more. `new` through a destroyed owner is the only error: the failed value's type is unknown, not `Unit`, so `b.x` and the result raise nothing more.
//~ ERROR R-Owner @11
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let v = 1;
        destroy a;
        let b = new[a.alloc] P { x: v };
        let r = b.x;
        forget b;
        r
    }
}
