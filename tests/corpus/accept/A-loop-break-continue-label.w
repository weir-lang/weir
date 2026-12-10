// corpus.md §5.U A-loop-break-continue-label ✅ W-Exit
//~ OUTCOME value 12
//~ TRACE step

// Labelled `loop 'outer`, `continue 'outer` and `break 'outer e` from an inner loop, plus bare `return` in a `Unit` helper.
fn ping(x: Int) -> Unit {
    if x > 1 { return } else { () };
    event("step")
}
fn main() -> Int {
    let i = 0;
    let sum = 0;
    loop 'outer {
        i = i +% 1;
        ping(i);
        loop {
            if i < 3 {
                sum = sum +% i;
                continue 'outer
            } else {
                break 'outer sum +% 9
            }
        }
    }
}
