// corpus.md §5.W.25 A-array-payload-fixes-home ✅ R-Home clause 10: an unplaced literal whose first home-relative payload is an array literal takes its home from the array's first element, as from a boxed payload, so its `destroy` frees every box through the `Free` serving that home (decision 4780)
// `only`'s single field is the array; `both` gives a boxed field and then the array (the two agree); `inner` reaches the boxes through an inner array and through homed struct elements, homed in an arena; `V`'s payload is an array; `G`'s glue builds a `Rows` in `heap` while its own home is the arena. No `destroy` leaves a block. Value 2 + 3 + 1 + 6 + 50 + 7 + 9 = 78.
//~ OUTCOME value 78
struct Only: destruct { c: Array[2] Box[home] Int }
struct Both: destruct { b: Box[home] Int, c: Array[2] Box[home] Int }
struct Rows: destruct { c: Array[2] Array[1] Box[home] Int }
struct I: destruct { b: Box[home] Int }
struct Is: destruct { c: Array[2] I }
enum E: destruct { V(Array[2] Box[home] Int), N }
struct G: destruct { b: Box[home] Int, n: &mut Int } drop[f: Free[home], al: Alloc[heap]] {
    let b = self.b;
    destroy b;
    let t = Rows { c: [[new[al] (4)], [new[al] (5)]] };
    let row = array_ref(&t.c, 1usize);
    let r = array_ref(row, 0usize);
    *self.n = **r +% 4;
    destroy t;
}
fn only[al: Alloc]() -> Int {
    let h = Only { c: [new[al] (2), new[al] (30)] };
    let r = array_ref(&h.c, 0usize);
    let n = **r;
    destroy h;
    n
}
fn both[al: Alloc]() -> Int {
    let h = Both { b: new[al] (1), c: [new[al] (20), new[al] (3)] };
    let r = array_ref(&h.c, 1usize);
    let n = **r +% *h.b;
    destroy h;
    n
}
fn inner[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let t = Rows { c: [[new[a.alloc] (10)], [new[a.alloc] (6)]] };
        let row = array_ref(&t.c, 1usize);
        let r = array_ref(row, 0usize);
        let n = **r;
        destroy t;
        let s = Is { c: [I { b: new[a.alloc] (40) }, I { b: new[a.alloc] (50) }] };
        let i = array_ref(&s.c, 1usize);
        let m = *i.b;
        destroy s;
        n +% m
    }
}
fn payload[al: Alloc]() -> Int {
    let e = V([new[al] (7), new[al] (70)]);
    let n = match &e { V(c) => { let r = array_ref(c, 0usize); **r }, N => 0 };
    destroy e;
    n
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    with a {
        let g = G { b: new[a.alloc] (8), n: &mut n };
        destroy g;
    };
    only[al]() +% both[al]() +% inner[al]() +% payload[al]() +% n
}
