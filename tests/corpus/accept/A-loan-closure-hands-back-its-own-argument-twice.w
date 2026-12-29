// corpus.md §5.K.208 A-loan-closure-hands-back-its-own-argument-twice ✅ R-Loan: a closure that returns its `&mut` parameter is called with its own result (value 0)
// Found by breaking the self-hosted check: with a mutant of `calls` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
enum E: forget copy { S(Int), T(Int, Int) }
struct P: forget { x: Int, y: Int, e: E }
struct W: forget { p: P, q: P, n: Int, i: usize }
fn main[al: Alloc, lk: Lock]() -> Int {
    let acc = 0;
    let w = W { p: P { x: 1, y: 2, e: S(3) }, q: P { x: 4, y: 5, e: T(6, 9) }, n: 8, i: 2usize };
    let mx = mutex<Int>(3);
    acc = acc +% lk.with_lock(&mx, |a: &mut Int| -> Int { 0});
    let bx = new[al] P { x: 13, y: 14, e: S(15) };
    let c3 = |p1: Int, p2: &mut Int| -> &mut Int {
        p2
    };
    let r6 = c3(79, c3(63, &mut w.q.x));
    destroy bx; 0}
