// corpus.md §5.O.3 A-owner-reassign-field ✅ W-Type: an owner held in an unhomed field is unbranded, so no type names its region (`alloc_ref(h.o, …)` is W-Name) and `h.o = arena[al]()` overwrites it by typing alone (value 1)

// Was R-owner-reassign-field, rejected by R-Owner clause 6's blanket ban on writing an owner place (decision 685). The old arena is released at the assignment, through its backing `al` (decision 704).
//~ OUTCOME value 1
struct Hold: forget { o: Arena, n: Int }
fn main[al: Alloc]() -> Int {
    let h = Hold { o: arena[al](), n: 1 };
    h.o = arena[al]();
    h.n
}
