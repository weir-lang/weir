// corpus.md §5.T A-enum-match-basic ✅ Basic enum construction and by-value, `&` and `&mut` `match`
//~ OUTCOME value 14
enum Opt: forget copy { Full(Int), Empty }
fn add_opt(o: Opt) -> Int {
    match o {
        Full(n) => n +% 1,
        Empty => 0,
    }
}
fn main() -> Int {
    let x = Full(4);
    let y = match &x { Full(p) => *p, Empty => 0 };
    match &mut x { Full(p) => *p = *p +% 5, Empty => () };
    add_opt(x) +% y +% add_opt(Empty)
}
