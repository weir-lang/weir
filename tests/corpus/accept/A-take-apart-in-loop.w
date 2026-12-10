// corpus.md §5.T A-take-apart-in-loop ✅ W-Match clause 3 with W-Exit clause 8: a struct made in a loop body and taken apart there is consumed in the iteration that made it, so the back edge owes nothing
// Three iterations each box `i`, take the struct apart and destroy the box: (0 + 0) + (1 + 1) + (2 + 2).
//~ OUTCOME value 6
struct P: forget { x: Int }
struct Entry: destruct { k: Int, b: Box[heap] P }
fn main[al: Alloc, f: Free]() -> Int {
    let i = 0;
    let s = 0;
    loop {
        if i == 3 { break s } else { () };
        let e = Entry { k: i, b: new[al] P { x: i } };
        let v = match e { Entry(k, b) => { let x = (*b).x; destroy[f] b; k +% x } };
        s = s +% v;
        i = i +% 1;
    }
}
//| for i in 0..3 { let Entry { k, b } = Entry { k: i, b: Box::new(P { x: i }) }; s = s +% k +% b.x; }
