// corpus.md §5.W.23 R-resize-raw-align-error-elem ❌ W-Name: a raw block whose element type is already in error has its alignment operand judged by no element: the unknown `nope` alone is reported
// W-Align clause 5 compares the operand with the element's alignment; an element type in error has none, so the operand 4 is not W-Align against `{error}`'s stand-in layout. Found by the mutation triage of `align_operand` (decision 9691).
//~ ERROR W-Name @6
//~ UNCHECKED ill-formed
fn main[al: Alloc]() -> Int {
    let grown = unsafe { resize_raw[al](nope, 2usize, 4usize, 4usize) };
    0
}
