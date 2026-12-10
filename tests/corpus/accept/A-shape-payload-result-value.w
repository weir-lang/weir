// corpus.md §5.T A-shape-payload-result-value ✅ A function reads its parameter's payload through a borrow and returns the value, not the borrow
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
fn get(o: &Opt) -> Int {
    match &*o {
        Full(p) => *p,
        Empty => 0,
    }
}
fn main() -> Int {
    let e = Full(4);
    let v = get(&e);
    e = Empty;
    v
}
