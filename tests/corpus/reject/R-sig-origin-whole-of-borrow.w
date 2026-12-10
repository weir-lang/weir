// corpus.md §5.K.33 R-sig-origin-whole-of-borrow ❌ R-Escape: `-> &{v} Pair` given `&p` borrows `p` itself
// (kills `src/check/calls.rs:1358:28: replace > with >= in Checker<'p>::eval_sig_origin_path`, `src/check/calls.rs:1358:32: replace && with || in Checker<'p>::eval_sig_origin_path`) a one-element path is the argument's own origins, not what `p` borrows, so `r` escapes `p`'s block.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
struct Pair: forget { data: &Int }
fn id(v: &Pair) -> &{v} Pair { v }
fn main() -> Int {
    let y = 2;
    let r = { let p = Pair { data: &y }; id(&p) };
    *r.data
}
