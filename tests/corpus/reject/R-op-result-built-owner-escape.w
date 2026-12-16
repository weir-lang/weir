// corpus.md §5.K.53 R-op-result-built-owner-escape ❌ R-Escape: an op result holding, in a struct or a `Mutex`, an arena the clause built from a Δ_inst `Alloc` depends on that instance
// `mk` returns an `S` and `mm` a `Mutex[S]` holding an arena whose backing is the Δ_inst `al` (`holds_instance`, R-HandOut clause 5), so each `with`'s value depends on `al`. (kills `delete match arm Ty::Named(..)` and `Ty::Boxed | RRef | Gen | Rc | Mutex` in `Index<'p>::holds_instance_in`)
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
use std::alloc::{FixedBuffer};
struct S: destruct { a: Arena }
effect Mk { tail op mk() -> S; tail op mm() -> Mutex[S]; }
handler H[al: Alloc] for Mk { tail mk() { S { a: arena[al]() } } tail mm() { mutex(S { a: arena[al]() }) } }
fn main[p: Process]() -> Int {
    let buf = array_repeat(0u8, 4096);
    let s = with al = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { with h = H[al] { h.mk() } };
    destroy s;
    let m = with al = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { with h = H[al] { h.mm() } };
    destroy m;
    0
}
