// corpus.md §5.K.1 A-drop-borrow-self-whole ✅ Drop glue may borrow `self` whole: there it is the struct being dropped, unlike a clause's handler state (decision 274)
//~ TRACE drop
struct G: destruct { n: Int } drop {
    let r = &self;
    event("drop")
}
fn main() -> Unit {
    let g = G { n: 1 };
    destroy g
}
