// corpus.md §5.T R-take-apart-borrow ❌ W-Type: a struct is taken apart by value only; a borrowing `match` has an enum scrutinee (W-Type clause 11)
// Borrow the fields instead (`&e.k`).
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
struct Entry: forget { k: Int, v: Int }
fn main() -> Int {
    let e = Entry { k: 7, v: 1 };
    match &e { Entry(k, v) => *k }
}
