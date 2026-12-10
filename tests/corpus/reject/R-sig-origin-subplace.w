// corpus.md §5.D.1 R-sig-origin-subplace ❌ R-Escape
// `get_data(v: &Pair) -> &{v.data} Int { v.data }` declares sub-place origin `{v.data}`, which still carries `v`'s referent origins in `Flow.origins`, so returning the borrow past the block that owns `v.data`'s referent is rejected (R-Escape; borrow-liveness monitor).
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
struct Pair: forget copy { data: &Int, other: &Int }
fn get_data(v: &Pair) -> &{v.data} Int { v.data }
fn main() -> Int {
    let x = 1;
    let r = { let y = 2; let p = Pair { data: &y, other: &x }; get_data(&p) };
    *r
}
