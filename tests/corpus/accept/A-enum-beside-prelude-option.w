// corpus.md §5.V A-enum-beside-prelude-option ✅ W-Name
// R-prelude-option-redeclared's neighbour: a user enum with its own variant names sits beside the prelude's `Option`, which `checked_add` returns (value 3).
//~ OUTCOME value 3
enum Maybe: forget copy { Just(Bool), Nothing }
fn main() -> Int {
    let m = Just(true);
    let n = match checked_add(1i32, 2i32) { Some(x) => 3, None => 0 };
    match m { Just(b) => if b { n } else { 0 }, Nothing => 0 }
}
