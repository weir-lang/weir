// corpus.md §5.T A-shape-payload-push-in-place ✅ R-ShapeStable: a payload borrow handed to a callee that changes a shape behind it survives the call
// Review advrev2 Expressiveness F7: `w` borrows `InWord`'s payload, a `Buf`, and `buf_push` changes the `Buf`'s shape. A write through an `&mut` whose referent holds no borrow lands inside it, so the variant of `*st` enclosing the payload is unchanged and `w` keeps its variant node (R-ShapeStable clause 5); `w` is pushed into twice. The callee is handed no alias of `*st` (R-Loan). Value 3.
//~ OUTCOME value 3
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
enum State: destruct { Idle, InWord(Buf<u8>[home]) }
fn add_byte[Alloc: Alloc](st: &mut State[_], b: u8) -> Unit {
    match &mut *st {
        Idle => (),
        InWord(w) => { buf_push<u8>[Alloc](w, b); buf_push<u8>[Alloc](w, b) },
    }
}
fn main[Alloc: Alloc, Free: Free]() -> usize {
    let st = InWord(buf_with_capacity<u8>[Alloc](0usize));
    match &mut st {
        Idle => (),
        InWord(w) => buf_push<u8>[Alloc](w, 1u8),
    } on_abort {
        destroy st;
    };
    add_byte[Alloc](&mut st, 2u8) on_abort {
        destroy st;
    };
    let n = match &st {
        Idle => 0usize,
        InWord(w) => w.len,
    };
    destroy st;
    n
}
//| fn add_byte(st: &mut State, b: u8) with Alloc, Free {
//|     match &mut *st { InWord(w) => { w.push(b); w.push(b) }, Idle => () }
//| }
