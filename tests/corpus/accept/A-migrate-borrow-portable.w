// corpus.md §5.O.5 A-migrate-borrow-portable ✅ As R-migrate-borrow-into-rc with `let x = P { v: 1 }; let r = &x.v;`

// what `r` reaches is portable, so it may move. Value 1.
//~ OUTCOME value 1
struct P: forget { v: Int }
fn main() -> Int {
    with io = WorkStealing {
        let x = P { v: 1 };
        let r = &x.v;
        io.readable();
        *r
    }
}
