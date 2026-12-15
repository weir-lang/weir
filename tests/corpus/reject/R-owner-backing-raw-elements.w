// corpus.md §5.K.61 R-owner-backing-raw-elements ❌ R-HandOut, R-Loan, R-Loan: pools held as a `Buf`'s elements, behind its raw pointer, are owners too: a generic callee that pops and destroys one, and a handler whose `finally` does, enter the backing the buffer's pools brought while `r` borrows `p`'s state
// `holds_instance` did not look through `Ptr[r] T`, so `&mut Buf<Pool>` and `Buf<Pool>` held no owner: the call of `popkill<Pool>` skipped decision 715's `destroys values of T` route and the `with` of `K<Pool>` its state's backings (decision 708), and both ran `t.free` through `p` with nothing entering `t` (accepted at d22c4ec2, `violation[receiver-loan]`). A raw pointer's and a slice view's elements now count (decision 722). Receiver-loan monitor.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @26
//~ ERROR R-Loan @35
//~ UNCHECKED violation receiver-loan
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
fn popkill<T: destruct>(v: &mut Buf<T>) -> Unit { match buf_pop<T>(v) { Some(x) => { destroy x }, None => () } }
handler K<T: destruct portable>[fr: Free](v: Buf<T>) for E {
    tail e() { () }
    finally { let b = self.v; popkill<T>(&mut b); destroy b }
}
fn called[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let q = pool[t](); let g = gen_new(q, 5);
        let b = buf_with_capacity<Pool>[al](1usize); buf_push<Pool>[al](&mut b, q);
        let r = p.peek();
        popkill<Pool>(&mut b);
        let v = *r; destroy b; v
    } }
}
fn state[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let q = pool[t](); let g = gen_new(q, 5);
        let b = buf_with_capacity<Pool>[al](1usize); buf_push<Pool>[al](&mut b, q);
        let r = p.peek();
        let v = with k = K<Pool>[al](b) { k.e(); 1 };
        *r +% v
    } }
}
fn main[al: Alloc]() -> Int { called[al]() +% state[al]() }
