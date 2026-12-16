// corpus.md §5.P.2 A-extern-body-answer-portable ✅ an extern body's `with` of `Hold` whose clause may move the task returns a portable `Int`
// As R-extern-body-answer-migrates, with the `with` body's value an `Int`, which `Hold`'s answer bound admits (decision 311).
//~ OUTCOME value 6
use std::alloc::{bump_alloc};
extern "C" fn sort_by(n: Int) -> Int {
    let a_buf = array_repeat(0u8, 4096); let c = with a = Bump(array_view_mut(&mut a_buf), 0usize) { with h = Hold[a] {
        h.a();
        n +% 1
    } };
    c
}
fn main() -> Int { sort_by(5) }
handler Hold[al: Alloc] for P {
    once a() cont k {
        let r = resume k(());
        hop();
        r
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
effect P {
    once op a() -> Unit;
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
