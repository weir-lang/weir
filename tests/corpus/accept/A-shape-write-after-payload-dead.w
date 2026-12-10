// corpus.md §5.T A-shape-write-after-payload-dead ✅ The enum is replaced after the last use of its payload borrow, and re-matched in a loop
//~ OUTCOME value 6
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let e = Full(4);
    let v = match &mut e {
        Full(p) => { let n = *p; e = Empty; n },
        Empty => 0,
    };
    let i = 0;
    let s = 0;
    loop {
        if i == 3 { break s +% v } else { () };
        s = s +% match &e { Full(p) => *p, Empty => 1 };
        e = Full(i);
        i = i +% 1
    }
}
