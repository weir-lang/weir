// forkjoin: a four-quarter fork-join over disjoint slices, as tasks of a `std::task::Scope`.
//
// A buffer of 0..15 is cut into four quarters, one `&mut` view each. Four
// tasks of the caller's executor square their own quarter; the scope's `with`
// ends once every one has, and only then does the parent read the whole buffer
// back. Each task captures a view the parent never names again, and the
// quarters are disjoint element ranges, so no two tasks write the same slot. `../forkjoin.weir` is the
// same program in surface syntax.
//
//   weir run examples/core/forkjoin.w      the sum of the squares, 0 + 1 + 4 + ... + 225
//   weir explore examples/core/forkjoin.w  every schedule, no monitor fires

// One task: square each element of its view.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::slice_mut as buf_slice_mut};
use std::slice::{index_mut as slice_ref_mut};
use std::task::{Tasks, Pool, Scope};
fn square(s: &mut Slice Int) -> Unit {
    for i in 0..s.len {
        let e = slice_ref_mut<Int>(&mut *s, i);
        let x = *e;
        *e = x *% x;
    }
}

// The four quarters, one task each. The bounds are constants, so the
// disjointness of the element ranges is a fact of the call sites.
fn quarters[t: Tasks portable migrates cross](v: &mut Buf<Int>) -> Unit requires v.len >= 16 {
    let q0 = buf_slice_mut<Int>(&mut *v, 0, 4);
    let q1 = buf_slice_mut<Int>(&mut *v, 4, 8);
    let q2 = buf_slice_mut<Int>(&mut *v, 8, 12);
    let q3 = buf_slice_mut<Int>(&mut *v, 12, 16);
    with ns = Scope[t](t.open()) {
        ns.fork(|| -> Unit { square(q0) });
        ns.fork(|| -> Unit { square(q1) });
        ns.fork(|| -> Unit { square(q2) });
        ns.fork(|| -> Unit { square(q3) })
    }
}

fn sum(v: &Buf<Int>) -> Int requires v.len >= 16 {
    let total = 0;
    for j in 0usize..16 { total = total +% buf_get<Int>(v, j) };
    total
}

fn main[a: Alloc, p: Panic, re: Reactor, sy: Sys, th: Threads]() -> Int {
    let v = buf_with_capacity<Int>[a](16);
    for i in 0..16 { buf_push<Int>[a](&mut v, i) };
    with t = Pool[re, sy, th](slots[a](), 2usize, atomic<Bool>(false)) {
        if 16usize <= v.len {
            quarters[t](&mut v)
        } else { p.panic("buffer holds fewer than 16 elements") }
    };
    let total = if 16usize <= v.len { sum(&v) } else { p.panic("buffer holds fewer than 16 elements") };
    destroy v;
    total
}

// `weir run examples/core/forkjoin.w` prints:
//> outcome: value 1240
//> trace:
