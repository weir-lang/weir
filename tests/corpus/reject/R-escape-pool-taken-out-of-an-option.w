// corpus.md §5.K.208 R-escape-pool-taken-out-of-an-option ❌ R-Escape: the match takes the pool of `r` out of `b2` and puts another in: `b2q` is destroyed, and what `rx` reads was made of it
// Found by breaking the self-hosted check: without what `regions_ended` (escape.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Escape @13
//~ UNCHECKED outcome
struct P: forget copy { x: Int, q: &Int }
struct WA: destruct { r: Gen[home] P, a: Pool }
fn rx<r: region>[pn: Panic](x: &WA) -> Int { (*[pn] (*x).r).x }
fn main[pn: Panic portable, al: Alloc]() -> Int {
    let z = 1; let acc = 0; let hy = new[al] (6);
    let a = pool[al]();
    let r = gen_new(a, P { x: 2, q: &z });
    let w = WA { r: r, a: a };
    let b2 = None<WA[a]>; match replace(&mut b2, Some<WA[a]>(w)) { Some(b2q) => destroy b2q, None => () };
    acc = acc +% match &b2 { Some(u3) => rx[pn](&*u3), None => 0 };
    destroy b2;
    destroy hy; 0}
