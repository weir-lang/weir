// corpus.md §5.T R-shape-payload-callee-gets-alias ❌ R-Loan, R-Escape: a payload borrow handed to a callee together with an alias of the enum
// A-shape-payload-push-in-place with `st` handed beside `w`: `clobber` replaces `*st` through it, then pushes into the dropped payload. Handing `st` writes what `w` borrows into (R-Loan *Handing*), and it retires `*st`'s variant node for every holder but `st` itself, so argument 1 is dead too.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
enum State: destruct { Idle, InWord(Buf<u8>[home]) }
fn clobber[Alloc: Alloc, Free: Free](w: &mut Buf<u8>[_], st: &mut State[_]) -> Unit {
    let old = replace(st, Idle);
    destroy old;
    buf_push<u8>[Alloc](w, 1u8)
}
fn reset_push[Alloc: Alloc, Free: Free](st: &mut State[_]) -> Unit {
    match &mut *st {
        Idle => (),
        InWord(w) => clobber[Alloc, Free](w, st),
    }
}
fn main[Alloc: Alloc, Free: Free]() -> usize {
    let st = InWord(buf_with_capacity<u8>[Alloc](1usize));
    reset_push[Alloc, Free](&mut st) on_abort {
        destroy st;
    };
    destroy st;
    0usize
}
//| fn clobber(w: &mut Buf<u8>, st: &mut State) with Alloc, Free { let old = replace(st, Idle); w.push(1u8) }
//| match &mut *st { InWord(w) => clobber(w, st), Idle => () }
