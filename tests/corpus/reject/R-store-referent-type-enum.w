// corpus.md §5.K.184 R-store-referent-type-enum ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, the slot an enum's payload
// A payload is a part of the enum's storage.
//~ ERROR R-Store @11
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
enum E: forget { S(&Bool), N }
struct P: forget { e: E, n: Int }
fn touch(p: &mut P, t: &Tok) -> Unit { (*p).e = S(&(*t).b); }
fn go(p: &mut P) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch(p, &t);
}
fn main() -> Int {
    let p = P { e: N, n: 0 };
    go(&mut p);
    match &p.e { S(b) => if **b { 1 } else { 0 }, N => 2 }
}
