// corpus.md §5.D.1 R-store-whole-payload ❌ W-Type, W-ExplicitDrop, R-Store, R-Loan, R-Escape (W-Type clause 18): `*x = e` through a handle or a `Box` owes what a store into a field does: no owner overwritten, no borrow put in an `Rc`, no payload borrow used after its variant is gone, no write of an `Arc`'s frozen payload, no borrow that ends first
//~ ERROR W-ExplicitDrop @13
//~ ERROR R-Store @17
//~ ERROR R-Loan @22
//~ ERROR W-Type @27
//~ ERROR R-Escape @32
struct Own: destruct { n: Int } drop { event("drop") }
struct H: forget copy { r: &Int }
struct P: forget copy { v: Int }
enum E: forget { A(Int), B }
fn owner[al: Alloc]() -> Unit {
    let b = new[al] Own { n: 1 };
    *b = Own { n: 2 };
    destroy[al] b
}
fn stored[fr: Free](c: Rc[_] H, r: &Int) -> Unit {
    *c = H { r: r };
    destroy[fr] c
}
fn variant[al: Alloc]() -> Int {
    let b = new[al] A(1);
    let v = match &*b { A(n) => { *b = B; *n }, B => 0 };
    destroy[al] b;
    v
}
fn frozen[fr: Free](c: Arc[_] P) -> Unit {
    *c = P { v: 2 };
    destroy[fr] c
}
fn longer[al: Alloc](z: &Int) -> Int {
    let b = new[al] H { r: z };
    { let n = 2; *b = H { r: &n } };
    let v = *b.r;
    destroy[al] b;
    v
}
fn main() -> Int { 0 }
