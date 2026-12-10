// corpus.md §5.L.4 R-reinit-borrow-revived ❌ R-Loan

// `bx` is destroyed and given a new box; `r` borrowed the old one (object-liveness monitor). `x` is destroyed and given a new box; `r` borrowed the old one, which stays dead.
//~ ERROR R-Loan @12
//~ UNCHECKED violation object-liveness
struct N: forget { v: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let bx = new[alloc] N { v: 1 };
    let r = &bx.v;
    destroy bx;
    bx = new[alloc] N { v: 2 };
    let y = *r;
    destroy bx;
    y
}
//| let r = &bx.v; destroy bx; bx = new[alloc] N { v: 2 }; let y = *r;
