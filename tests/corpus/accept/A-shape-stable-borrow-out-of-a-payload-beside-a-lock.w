// corpus.md §5.K.208 A-shape-stable-borrow-out-of-a-payload-beside-a-lock ✅ R-ShapeStable: a closure hands out a borrow of a payload by a function that may lend its other argument, a local, and nothing changes the enum's shape (value 0)
// Found by breaking the self-hosted check: with a mutant of `is_tied` (shape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
enum E: forget copy { N, S(Int), T(Int, Int) }
struct P: forget { x: Int, y: Int, e: E }
struct W: forget { p: P, q: P, n: Int, i: usize }
fn peekp(p: &P, z: &Int) -> &Int { match &p.e { S(x) => x, T(a, b) => a, N => z } }
effect Go { tail op go() -> Int;}
handler HB[al: Alloc, lk: Lock](mut w: &mut W) for Go {
tail go() {
    let z = 7;
    let acc = 0;
    let mx = mutex<Int>(3);
    acc = acc +% lk.with_lock(&mx, |a: &mut Int| -> Int { 0});
    let bx = new[al] P { x: 13, y: 14, e: S(15) };
    let c7 = || -> &Int {
        peekp(&self.w.q, &z)
    };
    destroy bx; 0}
}
fn main[al: Alloc, lk: Lock]() -> Int { let w = W { p: P { x: 1, y: 2, e: S(3) }, q: P { x: 4, y: 5, e: T(6, 9) }, n: 8, i: 2usize }; with g = HB[al, lk](&mut w) { 0} }
