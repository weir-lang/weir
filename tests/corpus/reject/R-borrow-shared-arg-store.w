// corpus.md §5.K.6 R-borrow-shared-arg-store ❌ W-Type
// `peek` stores `x` through its shared `&S` parameter: storage behind `&` is read-only (W-Type clause 15), which R-Store's *Calls* relies on when only `&mut` arguments absorb a call's origins, so `s.r` would keep a borrow of `inner` past its block (decision 301; found by mutation, `write-insert` on A-borrow-shared-arg).
//~ ERROR W-Type @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }

fn peek(s: &S, x: &Int) -> Int {
    s.r = x;
    *s.r
}

fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    let n = {
        let inner = 2;
        peek(&s, &inner)
    };
    *s.r
}
