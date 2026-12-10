// corpus.md §5.O.5 A-migrate-drop-glue-portable ✅ As R-migrate-drop-glue with only a portable `x` live across the `destroy`

// Value 1.
//~ OUTCOME value 1
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
fn main() -> Int {
    let x = 1;
    let d = D {};
    destroy d;
    x
}
