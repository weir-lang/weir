// corpus.md §5.U R-return-guarded-unconsumed ❌ R-Linear
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear

// An `on_abort` guard runs only when an abort crosses it, never on a structured exit: `return 0` inside `{ return 0 } on_abort { discard l }` leaves `l` unconsumed (R-Linear).
struct L: linear { x: Int }
fn main() -> Int {
    let l = L { x: 1 };
    if true {
        { return 0 } on_abort { discard l }
    } else {
        discard l;
        1
    }
}
