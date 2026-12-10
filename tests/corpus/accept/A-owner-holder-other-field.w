// corpus.md §5.O.3 A-owner-holder-other-field ✅ R-Owner

// Assigning another field (`h.n = 2`) of a struct that holds an owner is legal (value 2).
//~ OUTCOME value 2
struct Hold: forget { o: Arena, n: Int }
fn main[al: Alloc]() -> Int {
    let h = Hold { o: arena[al](), n: 1 };
    h.n = 2;
    h.n
}
