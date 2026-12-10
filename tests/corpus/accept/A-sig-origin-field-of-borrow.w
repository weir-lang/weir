// corpus.md §5.K.33 A-sig-origin-field-of-borrow ✅ R-Escape: `-> &{v.data} Int` given `&p` borrows what `p.data` borrows, not `p`
// (kills `src/check/calls.rs:1355:13: delete match arm ExprKind::Borrow(_, inner) in Checker<'p>::eval_sig_origin_path`, `src/check/calls.rs:1358:28: replace > with == in Checker<'p>::eval_sig_origin_path`, `src/check/calls.rs:1358:28: replace > with < in Checker<'p>::eval_sig_origin_path`) the field path reads the origins of the place under `&`, so `r` outlives `p`. Value 2.
//~ OUTCOME value 2
struct Pair: forget { data: &Int }
fn get_data(v: &Pair) -> &{v.data} Int { v.data }
fn main() -> Int {
    let y = 2;
    let r = { let p = Pair { data: &y }; get_data(&p) };
    *r
}
