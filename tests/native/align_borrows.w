// Full alignment through plain borrows: a `Simd[64] u8` (align 64) and a `Simd[8] f32` (align 32)
// in every storage a borrow can point into, read through `&`/`&mut` by `rd64`/`rd32`, whose
// loads claim the type's full alignment: locals, struct fields, enum payloads (local, in a field,
// boxed), step frames and call areas across a real suspension, an op result resumed through
// `cont k`, `par` branch locals, handler state, heap/arena/pool/byte-array-storage boxes, a `Gen`
// node read in place, `Rc`, arena `Ref`, raw slots and a slice of them, a closure's environment,
// drop glue reading through `self`, task frames driven by `par` branches, and the op results
// those tasks get through the executor's per-drive (per-thread comm copy) result field. Each
// source has its own lane values. Beside the vectors, a `P` (`align(128)`) and a `Q`
// (`align(4096)`) sit in the same
// storages (as fields of `S`, `E`'s variant `D`, `RV`, and on their own), read whole through
// `&`/`&mut` by `rp`/`rq`, whose loads claim `align 128`/`align 4096`; with them come a 4096-aligned
// local (LLVM's stack realignment), a `Q` passed inline and a `QB` (holding byte array) `byval`, a
// `Mutex[Q]`'s payload, a `with`'s exit slot carrying a `Q` out of an `abort`, a recursive
// suspending function whose frames (holding a `P` and a `Q`) come from the heap and from an arena,
// and `P`/`Q` op results resumed through `cont k` and into a `par` branch's comm copy. Every
// backend and the interpreter end `value -7760379703359220706`.
use std::alloc::{bump_alloc};
use std::slice::{index_ref_checked as slice_ref_checked};
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn rd64(x: &Simd[64] u8) -> Int { from<u8, Int>(simd_lane(*x, 63usize)) *% 1000 +% from<u8, Int>(simd_lane(*x, 0usize)) }
fn rd32(x: &Simd[8] f32) -> Int { sat<f32, Int>(simd_lane(*x, 7usize)) *% 1000 +% sat<f32, Int>(simd_lane(*x, 0usize)) }
fn rd64m(x: &mut Simd[64] u8) -> Int { from<u8, Int>(simd_lane(*x, 63usize)) *% 1000 +% from<u8, Int>(simd_lane(*x, 1usize)) }
fn rd32m(x: &mut Simd[8] f32) -> Int { sat<f32, Int>(simd_lane(*x, 7usize)) *% 1000 +% sat<f32, Int>(simd_lane(*x, 1usize)) }
fn v64(k: Int) -> Simd[64] u8 { simd_with_lane(simd_splat<Simd[64] u8>(wrap<Int, u8>(k)), 63usize, wrap<Int, u8>(k +% 100)) }
fn v32(k: Int) -> Simd[8] f32 { simd_with_lane(simd_splat<Simd[8] f32>(nearest<Int, f32>(k)), 7usize, nearest<Int, f32>(k +% 200)) }
struct P: forget copy align(128) { t: u8, x: Int }
struct Q: forget copy align(4096) { t: u8, x: Int, y: u8 }
struct QB: forget align(4096) { t: u8, b: Array[16] u8, x: Int }
fn mp(k: Int) -> P { P { t: wrap<Int, u8>(k), x: k *% 7 } }
fn mq(k: Int) -> Q { Q { t: wrap<Int, u8>(k), x: k *% 11, y: wrap<Int, u8>(k +% 3) } }
fn rp(x: &P) -> Int { let c = *x; mix(c.x, from<u8, Int>(c.t)) }
fn rq(x: &Q) -> Int { let c = *x; mix(c.x, from<u8, Int>(c.y)) }
fn rpm(x: &mut P) -> Int { let c = *x; mix(c.x, from<u8, Int>(c.t) +% 1) }
fn rqm(x: &mut Q) -> Int { let c = *x; mix(c.x, from<u8, Int>(c.y) +% 1) }
fn rpq(p: &P, q: &Q) -> Int { mix(rp(p), rq(q)) }
struct S: forget copy { t: u8, v: Simd[64] u8, u: u8, w: Simd[8] f32, p: P, z: u8, q: Q }
enum E: forget copy { A(u8, Simd[64] u8), B(u8, Simd[8] f32), C(u8, Simd[64] u8, u8, Simd[8] f32), D(u8, P, u8, Q), N }
struct H: forget copy { t: u8, e: E }
fn mk(k: Int) -> S { S { t: 1u8, v: v64(k), u: 2u8, w: v32(k), p: mp(k), z: 3u8, q: mq(k) } }
fn mke(k: Int) -> E { C(3u8, v64(k), 4u8, v32(k)) }
fn mkd(k: Int) -> E { D(5u8, mp(k), 6u8, mq(k)) }
fn rs(s: &S) -> Int { mix(mix(rd64(&s.v), rd32(&s.w)), rpq(&s.p, &s.q)) }
fn re(e: &E) -> Int {
    match &*e {
        A(t, v) => rd64(v),
        B(t, w) => rd32(w),
        C(t, v, u, w) => mix(rd64(v), rd32(w)),
        D(t, p, u, q) => rpq(p, q),
        N => 0,
    }
}
// a `Q` passed inline, a `QB` (it holds byte array) `byval`
fn byq(q: Q) -> Int { rq(&q) }
fn byqb(q: QB) -> Int { mix(q.x, from<u8, Int>(byte_at(array_view(&q.b), 3usize))) }
// 1-3: locals, struct fields, enum payloads (local, in a struct field, in a box)
fn locals[al: Alloc, l: Lock]() -> Int {
    let v = v64(1);
    let w = v32(1);
    let acc = mix(rd64(&v), rd32(&w));
    let acc = mix(acc, rd64m(&mut v));
    let acc = mix(acc, rd32m(&mut w));
    let s = mk(2);
    let acc = mix(acc, rs(&s));
    let acc = mix(acc, rd64(&s.v));
    let acc = mix(acc, rd64m(&mut s.v));
    let acc = mix(acc, rd32m(&mut s.w));
    let e = mke(3);
    let acc = mix(acc, re(&e));
    let ea = A(5u8, v64(4));
    let acc = mix(acc, match &ea { A(t, v) => rd64(v), B(t, w) => rd32(w), C(t, v, u, w) => 0, D(t, p, u, q) => 0, N => 0 });
    let eb = B(5u8, v32(5));
    let acc = mix(acc, match &mut eb { A(t, v) => rd64m(v), B(t, w) => rd32m(w), C(t, v, u, w) => 0, D(t, p, u, q) => 0, N => 0 });
    let h = H { t: 6u8, e: mke(6) };
    let acc = mix(acc, re(&h.e));
    let acc = mix(acc, match &h.e { A(t, v) => 0, B(t, w) => 0, C(t, v, u, w) => mix(rd64(v), rd32(w)), D(t, p, u, q) => 0, N => 0 });
    let b = new[al] C(7u8, v64(7), 8u8, v32(7));
    let acc = mix(acc, re(&*b));
    let acc = mix(acc, match &*b { A(t, v) => 0, B(t, w) => 0, C(t, v, u, w) => mix(rd64(v), rd32(w)), D(t, p, u, q) => 0, N => 0 });
    destroy b;
    // `P` and `Q` locals (a 4096-aligned `alloca`: the stack is realigned), in `S`'s fields, in
    // `E`'s payload (local, in a struct field, boxed), passed inline and `byval`, in a `Mutex`
    let p = mp(8);
    let q = mq(8);
    let acc = mix(acc, rpq(&p, &q));
    let acc = mix(acc, mix(rpm(&mut p), rqm(&mut q)));
    let acc = mix(acc, byq(q));
    let acc = mix(acc, byqb(QB { t: 9u8, b: array_repeat(0u8, 16), x: 9 }));
    let acc = mix(acc, mix(rpm(&mut s.p), rqm(&mut s.q)));
    let ed = mkd(9);
    let acc = mix(acc, re(&ed));
    let acc = mix(acc, match &mut ed { A(t, v) => 0, B(t, w) => 0, C(t, v, u, w) => 0, D(t, p, u, q) => mix(rpm(p), rqm(q)), N => 0 });
    let hd = H { t: 10u8, e: mkd(10) };
    let acc = mix(acc, re(&hd.e));
    let bd = new[al] D(5u8, mp(11), 6u8, mq(11));
    let acc = mix(acc, re(&*bd));
    destroy bd;
    let m = mutex(mq(12));
    let acc = mix(acc, l.with_lock(&m, |x: &mut Q| -> Int { rqm(x) }));
    acc
}
// 16: a closure's environment, capturing the vector and a borrow of one
fn closures() -> Int {
    let v = v64(10);
    let w = v32(10);
    let s = mk(11);
    let p = mp(12);
    let q = mq(12);
    let c = |i: Int| -> Int { mix(mix(mix(rd64(&v), rd32(&w)), rpq(&p, &q)), i) };
    let rw = &s;
    let d = |i: Int| -> Int { mix(rs(rw), i) };
    mix(c(1), d(2))
}
// 7-13: heap box, arena, pool and `Gen`, `Rc`, arena `Ref`, raw slots and a slice of them
fn heaps[al: Alloc, fr: Free, p: Panic]() -> Int {
    let b = new[al] S { t: 1u8, v: v64(20), u: 2u8, w: v32(20), p: mp(20), z: 3u8, q: mq(20) };
    let acc = mix(rs(&*b), rd64(&b.v));
    destroy b;
    let ar = arena[al]();
    let ab = with ar { new[ar.alloc] S { t: 1u8, v: v64(21), u: 2u8, w: v32(21), p: mp(21), z: 3u8, q: mq(21) } };
    let acc = mix(acc, rs(&*ab));
    let ae = with ar { new[ar.alloc] C(3u8, v64(22), 4u8, v32(22)) };
    let acc = mix(acc, re(&*ae));
    let ad = with ar { new[ar.alloc] D(5u8, mp(22), 6u8, mq(22)) };
    let acc = mix(acc, re(&*ad));
    let aq = alloc_ref(ar, mq(22));
    let acc = mix(acc, rq(&*aq));
    destroy ad;
    let rf = alloc_ref(ar, mk(23));
    let acc = mix(acc, rs(&*rf));
    let acc = mix(acc, rd64(&rf.v));
    destroy ab;
    destroy ae;
    destroy ar;
    let pl = pool[al]();
    let pb = with pl { new[pl.alloc] S { t: 1u8, v: v64(24), u: 2u8, w: v32(24), p: mp(24), z: 3u8, q: mq(24) } };
    let acc = mix(acc, rs(&*pb));
    destroy pb;
    let pd = with pl { new[pl.alloc] D(5u8, mp(24), 6u8, mq(24)) };
    let acc = mix(acc, re(&*pd));
    destroy pd;
    let g = gen_new(pl, mk(25));
    let gc = gen_get[p](g);
    let acc = mix(acc, rs(&gc));
    // `&(*[p] g).v` is W-Type (no borrow into a `Gen` node): read the field in place by value
    let gv = (*[p] g).v;
    let acc = mix(acc, rd64(&gv));
    let gq = (*[p] g).q;
    let acc = mix(acc, rq(&gq));
    destroy pl;
    let rc1 = rc[al](mk(26));
    let acc = mix(acc, rs(&*rc1));
    let acc = mix(acc, rd32(&rc1.w));
    let acc = mix(acc, rpq(&rc1.p, &rc1.q));
    destroy rc1;
    let rcq = rc[al](mq(26));
    let acc = mix(acc, rq(&*rcq));
    destroy rcq;
    let rp: Ptr[_] S = alloc_raw<S>[al](2usize);
    let acc = unsafe {
        ptr_write(rp, mk(27));
        ptr_write(ptr_offset(rp, 1usize), mk(28));
        let r0 = ptr_ref(rp);
        let acc = mix(acc, rs(r0));
        let sl = ptr_slice(rp, 2usize);
        let r1 = slice_ref_checked<S>[p](sl, 1usize);
        let acc = mix(acc, rs(r1));
        let acc = mix(acc, rd64(&r1.v));
        let acc = mix(acc, rq(&r1.q));
        free_raw[al](rp, 2usize);
        let rq2: Ptr[_] Q = alloc_raw<Q>[al](2usize);
        ptr_write(rq2, mq(29));
        ptr_write(ptr_offset(rq2, 1usize), mq(30));
        let acc = mix(acc, rq(ptr_ref(ptr_offset(rq2, 1usize))));
        let acc = mix(acc, rqm(ptr_mut(rq2)));
        free_raw[al](rq2, 2usize);
        acc
    };
    acc
}
// 13: an own-storage allocator over a byte array buffer
handler Fixed(mut buf: Array[131072] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut self.buf), &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn storage() -> Int {
    with fb = Fixed(array_repeat(0u8, 131072), 0usize) {
        let x = new[fb] S { t: 1u8, v: v64(30), u: 2u8, w: v32(30), p: mp(30), z: 3u8, q: mq(30) };
        let b = new[fb] S { t: 1u8, v: v64(31), u: 2u8, w: v32(31), p: mp(31), z: 3u8, q: mq(31) };
        let e = new[fb] C(3u8, v64(32), 4u8, v32(32));
        let d = new[fb] D(5u8, mp(33), 6u8, mq(33));
        let q = new[fb] Q { t: 34u8, x: 34, y: 7u8 };
        let acc = mix(mix(rs(&*x), rs(&*b)), re(&*e));
        let acc = mix(mix(acc, re(&*d)), rq(&*q));
        destroy x;
        destroy b;
        destroy e;
        destroy d;
        destroy q;
        acc
    }
}
// 4, 15, 17: step frames across a real suspension (the `with` body parks; `finally` resumes it)
effect Park {
    linear op park() -> Unit;
    linear op give() -> Simd[64] u8;
    linear op give32() -> Simd[8] f32;
    linear op givep() -> P;
    linear op giveq() -> Q;
}
handler Sched(mut q: Queue[Unit, linear], mut g: Queue[Simd[64] u8, linear], mut h: Queue[Simd[8] f32, linear], mut gp: Queue[P, linear], mut gq: Queue[Q, linear], mut n: Int, mut m: Int, mut o: Int, mut np: Int, mut nq: Int) for Park {
    linear park() cont k { push(self.q, k); self.n = self.n +% 1 }
    linear give() cont k { push(self.g, k); self.m = self.m +% 1 }
    linear give32() cont k { push(self.h, k); self.o = self.o +% 1 }
    linear givep() cont k { push(self.gp, k); self.np = self.np +% 1 }
    linear giveq() cont k { push(self.gq, k); self.nq = self.nq +% 1 }
    finally {
        loop {
            if self.n > 0 {
                self.n = self.n -% 1;
                let k = pop(self.q);
                resume k(())
            } else if self.m > 0 {
                self.m = self.m -% 1;
                let k = pop(self.g);
                resume k(v64(90))
            } else if self.o > 0 {
                self.o = self.o -% 1;
                let k = pop(self.h);
                resume k(v32(91))
            } else if self.np > 0 {
                self.np = self.np -% 1;
                let k = pop(self.gp);
                resume k(mp(92))
            } else if self.nq > 0 {
                self.nq = self.nq -% 1;
                let k = pop(self.gq);
                resume k(mq(93))
            } else {
                break
            }
        };
        drop_empty(self.q);
        drop_empty(self.g);
        drop_empty(self.h);
        drop_empty(self.gp);
        drop_empty(self.gq)
    }
}
fn step[s: Park](k: Int) -> Int {
    let v = v64(k);
    let w = v32(k);
    let x = mk(k +% 1);
    let e = mke(k +% 2);
    let p = mp(k +% 3);
    let q = mq(k +% 4);
    let d = mkd(k +% 5);
    s.park();
    let acc = mix(mix(rd64(&v), rd32(&w)), rs(&x));
    let acc = mix(acc, re(&e));
    let acc = mix(acc, mix(rpq(&p, &q), re(&d)));
    mix(acc, mix(rd64m(&mut v), rqm(&mut q)))
}
fn outer[s: Park]() -> Int {
    let a = v64(40);
    let b = mk(41);
    s.park();
    let r = step[s](42);
    s.park();
    mix(mix(r, rd64(&a)), rs(&b))
}
fn taker[s: Park]() -> Int {
    let v = s.give();
    let w = s.give32();
    let p = s.givep();
    let q = s.giveq();
    mix(mix(rd64(&v), rd32(&w)), rpq(&p, &q))
}
// a recursive suspending function: its frames (a `P` and a `Q` live across `park`) come from its
// `Alloc`, the heap's (`weir_rt_frame_alloc` at 4096) or an arena's (`weir_rt_arena_alloc`)
fn deep[s: Park, al: Alloc](n: Int) -> Int {
    let p = mp(n);
    let q = mq(n +% 1);
    s.park();
    let r = if n > 0 { deep[s, al](n -% 1) } else { 0 };
    mix(mix(r, rp(&p)), rqm(&mut q))
}
fn frames[al: Alloc]() -> Int {
    let res = 0;
    with s = Sched(queue(), queue(), queue(), queue(), queue(), 0, 0, 0, 0, 0) {
        let acc = step[s](35);
        let acc = mix(acc, outer[s]());
        let acc = mix(acc, taker[s]());
        res = mix(acc, deep[s, al](3))
    };
    let ar = arena[al]();
    let res2 = 0;
    with s = Sched(queue(), queue(), queue(), queue(), queue(), 0, 0, 0, 0, 0) {
        res2 = with ar { deep[s, ar.alloc](3) }
    };
    destroy ar;
    mix(res, res2)
}
// 5, 6: `par` branch locals, handler state
effect Qy { tail op q() -> Int; }
handler ParH[th: Threads](v: Simd[64] u8, w: Simd[8] f32, p: P, q: Q) for Qy shared cross {
    tail q() {
        let acc = atomic(0);
        par[th] i in 0..2 {
            let v = v64(50 +% i);
            let s = mk(52 +% i);
            let e = mke(54 +% i);
            let q = mq(55 +% i);
            let d = mkd(56 +% i);
            let o = fetch_add(&acc, mix(mix(mix(rd64(&v), rs(&s)), re(&e)), mix(rqm(&mut q), re(&d))), SeqCst);
            ()
        };
        mix(atomic_load(&acc, SeqCst), mix(mix(rd64(&self.v), rd32(&self.w)), rpq(&self.p, &self.q)))
    }
}
handler St(s: S, e: E) for Qy {
    tail q() { mix(mix(mix(rs(&self.s), re(&self.e)), rd64(&self.s.v)), rq(&self.s.q)) }
}
fn states[th: Threads]() -> Int {
    let a = with h = ParH[th](v64(56), v32(56), mp(56), mq(56)) { h.q() };
    let b = with h = St(mk(57), mke(58)) { h.q() };
    let c = with h = St(mk(59), mkd(60)) { h.q() };
    mix(mix(a, b), c)
}
// 18: frames driven by `par` branches of a shared executor
// The executor's frame is driven from several threads, so its per-drive fields (the op results a
// resume writes, `s.res.<ty>`) live in a per-thread comm copy (`weir_rt_comm`): `give`/`give32`
// resume with a vector there (`givep`/`giveq` with a `P`/`Q`: the frame, and so its copy, is
// 4096-aligned), which the task then reads through a borrow. Only branches on
// started threads (`i > 0`) drive, so the copy is used on every run, not only when a started
// thread wins the race for a task.
effect Ex {
    once op yld() -> Unit;
    once op give(k: Int) -> Simd[64] u8;
    once op give32(k: Int) -> Simd[8] f32;
    once op givep(k: Int) -> P;
    once op giveq(k: Int) -> Q;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
    once yld() cont k { slot_push_ready(self.s, k) }
    once give(n: Int) cont k { resume k(v64(n)) }
    once give32(n: Int) cont k { resume k(v32(n)) }
    once givep(n: Int) cont k { resume k(mp(n)) }
    once giveq(n: Int) cont k { resume k(mq(n)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i > 0 {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            } else {
                ()
            }
        };
        slot_drop(self.s)
    }
}
fn driven[th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Exec[th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let v = v64(60);
            let s = mk(61);
            ex.yld();
            let r = ex.give(64);
            let o = fetch_add(&got, mix(mix(rd64(&v), rs(&s)), rd64(&r)), SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            let w = v32(62);
            let e = mke(63);
            ex.yld();
            let q = ex.give32(65);
            let o = fetch_add(&got, mix(mix(rd32(&w), re(&e)), rd32(&q)), SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            let q = mq(66);
            let d = mkd(67);
            ex.yld();
            let a = ex.givep(68);
            let b = ex.giveq(69);
            let o = fetch_add(&got, mix(mix(rqm(&mut q), re(&d)), rpq(&a, &b)), SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
// 19: a `with`'s exit slot, which carries the `Q` an `abort` leaves with
effect Fl { fallible op fl(k: Int) -> Int; }
handler Ab for Fl { fallible fl(k: Int) { abort(mq(k)) } }
fn exits() -> Int {
    let r = with f = Ab { let z = f.fl(75); mq(z) };
    let acc = rq(&r);
    let r2 = with f = Ab { mq(76) };
    mix(acc, rqm(&mut r2))
}
// 14: drop glue reading the vectors through `self` (a local's and a heap box's) and reporting
// through a capability
effect Snk { tail op put(x: Int) -> Unit; }
handler Sink(a: &Atomic[Int]) for Snk shared { tail put(x: Int) { let o = fetch_add(self.a, x, SeqCst); () } }
struct RV: destruct { t: u8, v: Simd[64] u8, u: u8, w: Simd[8] f32, p: P, z: u8, q: Q } drop[s: Snk] { s.put(mix(mix(rd64(&self.v), rd32(&self.w)), rpq(&self.p, &self.q))) }
fn dropped[al: Alloc]() -> Int {
    let sunk = atomic(0);
    with sk = Sink(&sunk) {
        let a = RV { t: 1u8, v: v64(70), u: 2u8, w: v32(70), p: mp(70), z: 4u8, q: mq(70) };
        let b = new[al] RV { t: 1u8, v: v64(71), u: 2u8, w: v32(71), p: mp(71), z: 4u8, q: mq(71) };
        destroy a;
        destroy b
    };
    atomic_load(&sunk, SeqCst)
}
fn main[th: Threads, al: Alloc, fr: Free, p: Panic, l: Lock]() -> Int {
    let acc = locals[al, l]();
    let acc = mix(acc, closures());
    let acc = mix(acc, heaps[al, fr, p]());
    let acc = mix(acc, storage());
    let acc = mix(acc, frames[al]());
    let acc = mix(acc, states[th]());
    let acc = mix(acc, driven[th, al]());
    let acc = mix(acc, exits());
    mix(acc, dropped[al]())
}
