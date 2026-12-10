// corpus.md §5.U A-break-owner-destroyed-other-path ✅ R-Owner
//~ OUTCOME value 5
//~ EVERY value 5

// One `break` path keeps `a` owned; the other destroys `a` before `break`. Because `Arena` is `forget`, `merge` joins the two `break` states without error and `a` is unowned after the loop.
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let x = loop {
        if coin() {
            break 5
        } else {
            destroy a;
            break 5
        }
    };
    x
}
