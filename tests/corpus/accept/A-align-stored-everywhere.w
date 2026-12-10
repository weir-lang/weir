// corpus.md §5.W.23 A-align-stored-everywhere ✅ W-Align: an `align(128)` struct in a local, raw slots of the root heap, of an arena (after a 3-byte allocation) and of a pool, boxes in the arena, the pool and a user allocator, a `Buf` (stride 128), a frame live across a suspension and a `par` branch: every address the program sees is 128-aligned and every value reads back, in both runtimes (decision 3877)
// `ptr_align_offset(p, 128)` is 0 for each raw slot and each `Buf` element (a misaligned one would add 1000000), and the user allocator `Check` sees each request it serves (the box and the `Buf`'s growth) answered at its alignment (trace `aligned` four times). A local, a step frame and a `par` branch have no address a program can read; each holds a `C` read through a borrow, which native code loads at `align 128` (the trap-checked build of `tests/native/align_borrows.w` checks those addresses). Value: the sum of `10 * a + b` over every value read (2781).
//~ OUTCOME value 2781
//~ TRACE aligned, aligned, aligned, aligned
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked};
struct C: forget copy align(128) { a: u64, b: u8 }
fn mk(k: u64) -> C { C { a: k, b: 1u8 } }
fn rd(c: &C) -> u64 { c.a *% 10u64 +% from<u8, u64>(c.b) }
fn off(o: usize) -> u64 { if o == 0usize { 0u64 } else { 1000000u64 } }
handler Check[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) {
        let a = l.align;
        let m = up.alloc(l);
        if ptr_align_offset(unsafe { mem_ptr(&m) }, a) == 0usize { event("aligned") } else { event("off") };
        m
    }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn raw[c: Alloc](k: u64) -> u64 {
    let p = alloc_raw<C>[c](2usize);
    let q = ptr_offset(p, 1usize);
    let o = off(ptr_align_offset(p, 128usize)) +% off(ptr_align_offset(q, 128usize));
    unsafe { ptr_write(p, mk(k)); ptr_write(q, mk(k +% 1u64)) };
    let v = unsafe { rd(ptr_ref(p)) +% rd(ptr_ref(q)) };
    unsafe { free_raw[c](p, 2usize) };
    o +% v
}
fn boxed[c: Alloc](k: u64) -> u64 {
    let b = new[c] C { a: k, b: 2u8 };
    let v = rd(&*b);
    destroy b;
    v
}
fn bufs[c: Alloc, p: Panic]() -> u64 {
    let v = buf_with_capacity<C>[c](1usize);
    for i in 0..4 { buf_push<C>[c](&mut v, mk(wrap<Int, u64>(i) +% 20u64)) };
    let s = buf_slice_checked<C>[p](&v, 0usize, 4usize);
    let q = slice_ptr(s);
    let acc = 0u64;
    for i in 0..4 {
        let e = ptr_offset(q, wrap<Int, usize>(i));
        acc = acc +% off(ptr_align_offset(e, 128usize)) +% unsafe { rd(ptr_ref(e)) }
    };
    destroy[c] v;
    acc
}
effect Park { linear op park() -> Unit; }
handler Sched(mut q: Queue[Unit, linear], mut n: Int) for Park {
    linear park() cont k { push(self.q, k); self.n = self.n +% 1 }
    finally {
        loop {
            if self.n > 0 { self.n = self.n -% 1; let k = pop(self.q); resume k(()) } else { break }
        };
        drop_empty(self.q)
    }
}
fn step[s: Park](k: u64) -> u64 {
    let c = mk(k);
    s.park();
    rd(&c)
}
fn frames() -> u64 {
    let res = 0u64;
    with s = Sched(queue(), 0) { res = step[s](30u64) +% step[s](31u64) };
    res
}
effect Q { tail op q() -> u64; }
handler Par[th: Threads] for Q shared cross {
    tail q() {
        let acc = atomic(0u64);
        par[th] i in 0..2 {
            let c = mk(wrap<Int, u64>(i) +% 40u64);
            let o = fetch_add(&acc, rd(&c), SeqCst);
            ()
        };
        atomic_load(&acc, SeqCst)
    }
}
fn branches[th: Threads]() -> u64 { with h = Par[th] { h.q() } }
fn main[th: Threads, al: Alloc, p: Panic]() -> u64 {
    let local = mk(1u64);
    let acc = rd(&local);
    let acc = acc +% raw[al](2u64);
    let a = arena[al]();
    let acc = acc +% with a {
        let x = alloc_raw<u8>[a.alloc](3usize);
        raw[a.alloc](4u64) +% boxed[a.alloc](5u64)
    };
    let pl = pool[al]();
    let acc = acc +% with pl { raw[pl.alloc](6u64) +% boxed[pl.alloc](7u64) };
    destroy pl;
    let acc = with ch = Check[al] { acc +% boxed[ch](8u64) +% bufs[ch, p]() };
    acc +% frames() +% branches[th]()
}
