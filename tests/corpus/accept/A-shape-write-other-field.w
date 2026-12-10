// corpus.md §5.T A-shape-write-other-field ✅ A write to a struct field holding no enum leaves a payload borrow into a sibling field live
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
struct Pt: forget copy { x: Int }
struct S: forget copy { e: Opt, pt: Pt }
fn main() -> Int {
    let s = S { e: Full(3), pt: Pt { x: 0 } };
    match &mut s.e {
        Full(p) => { s.pt = Pt { x: 1 }; *p +% s.pt.x },
        Empty => 0,
    }
}
