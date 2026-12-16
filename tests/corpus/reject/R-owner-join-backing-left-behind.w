// corpus.md §5.K.58 R-owner-join-backing-left-behind ❌ R-Bound: an arena is the handed `p` on the path through `hop()` and one backed by the exclusive `b` on the other, and allocates through after the join Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// The flow joins the paths: after the `if`, `s` may be backed by `b` and `hop()` may have left `b` behind, so the allocation's region capability uses `b` on another thread (`backing_uids` at `recheck_caps`, decision 698). No path does both: the unchecked run ends with value 1; the check is path-insensitive here, and no other diagnostic stands at `hop()`'s line. (kills `replace Checker<'p>::backing_uids -> Vec<usize> with vec![]`, `… with vec![0]`)
//~ ERROR R-Bound @16
use std::alloc::{bump_alloc};
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn g[mv: Io](p: Arena) -> Int {
    let buf = array_repeat(0u8, 8192);
    with b = Bump(array_view_mut(&mut buf), 0usize) {
        let s = if coin() { hop[mv](); p } else { forget p; arena[b]() };
        with s { let f = alloc_raw<Int>[s.alloc](16usize); () };
        forget s;
        1
    }
}
fn main[al: Alloc]() -> Int { with mv = WorkStealing { g[mv](arena[al]()) } }
