// corpus.md §5.T A-take-apart-homed ✅ W-Match clause 3: taking apart a homed struct `W[a]` binds its `Box[home] P` field as `Box[a] P`, the home substituted as a variant's payload's is (R-Home), and the box is freed in the arena it lives in
// The arena is released after the box is destroyed through it.
//~ OUTCOME value 5
struct P: forget { x: Int }
struct W: destruct { n: Int, b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w: W[a] = with a { W { n: 2, b: new[a.alloc] P { x: 3 } } };
    let r = match w { W(n, b) => { let x = (*b).x; with a { destroy[a.free] b }; n +% x } };
    destroy a;
    r
}
//| let W { n, b } = w;
