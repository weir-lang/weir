// `weir build --cost-report` over frames the program's own code starts (tests/cli/cost_report.rs
// `cost_report_goldens`), with no std or prelude unit: a callee started twice on one line and
// once on another; recursive suspending functions whose frames are blocks of the runtime's frame
// pool (one of an odd size, one a whole class), chunks of an arena (several in one request, and
// over-aligned), of a pool and of a user `Alloc` handler; tasks of an executor of its own, their
// frames from its slots table's backing or the frame pool, driven by `par` branches; a `dyn`
// call's frame; a closure that allocates; two allocations on one line; block moves (fields,
// stores, arguments in memory, one of exactly 64 bytes, a `put_bytes`); a generic function's
// two instances.
effect Park { linear op park() -> Unit; }
handler Sched(mut q: Queue[Unit, linear], mut n: Int) for Park {
    linear park() cont k { push(self.q, k); self.n = self.n +% 1 }
    finally {
        loop {
            if self.n > 0 {
                self.n = self.n -% 1;
                let k = pop(self.q);
                resume k(())
            } else {
                break
            }
        };
        drop_empty(self.q)
    }
}
handler Count[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
struct B4: forget copy { a: Int, b: Int, c: Int, d: Int }
struct B16: forget copy { a: B4, b: B4, c: B4, d: B4 }
struct B64: forget copy { a: B16, b: B16, c: B16, d: B16 }
struct V: forget copy { v: Simd[64] u8, t: u8 }
fn b4(k: Int) -> B4 { B4 { a: k, b: k +% 1, c: k +% 2, d: k +% 3 } }
fn b16(k: Int) -> B16 { B16 { a: b4(k), b: b4(k +% 4), c: b4(k +% 8), d: b4(k +% 12) } }
fn b64(k: Int) -> B64 { B64 { a: b16(k), b: b16(k +% 16), c: b16(k +% 32), d: b16(k +% 48) } }
fn r16(x: &B16) -> Int { mix(x.a.a, x.d.d) }
fn r64(x: &B64) -> Int { mix(r16(&x.a), r16(&x.d)) }
fn rv(x: &V) -> Int { from<u8, Int>(simd_lane(x.v, 63usize)) }
fn mv(k: Int) -> V { V { v: simd_splat<Simd[64] u8>(wrap<Int, u8>(k)), t: 1u8 } }
struct M8: forget copy { a: Array[8] Int }
struct M16: forget copy { a: Array[16] Int }
struct HM: forget copy { t: u8, m: M16 }
fn m8(k: Int) -> M8 { M8 { a: array_repeat(k, 8usize) } }
fn m16(k: Int) -> M16 { M16 { a: array_repeat(k, 16usize) } }
fn rm8(m: M8) -> Int { array_get(&m.a, 7usize) }
fn rm16(m: M16) -> Int { array_get(&m.a, 15usize) }
// started twice on one line and once on the next; started with an argument in memory
fn leaf[s: Park](k: Int) -> Int { s.park(); k }
fn leafm[s: Park](m: M16) -> Int { s.park(); rm16(m) }
fn starts[s: Park]() -> Int {
    let a = leaf[s](1) +% leaf[s](2);
    let b = leaf[s](3);
    mix(a +% b, leafm[s](m16(4)))
}
// recursive: each call's frame is a block of the frame pool, or a chunk of an arena or a pool
fn small[s: Park, al: Alloc](n: Int) -> Int {
    let a = b16(n);
    let b = b16(n +% 1);
    let c = b4(n);
    s.park();
    let r = if n > 0 { small[s, al](n -% 1) } else { 0 };
    mix(mix(r, r16(&a)), mix(r16(&b), c.a))
}
fn big[s: Park, al: Alloc](n: Int) -> Int {
    let a = b64(n);
    let b = b64(n +% 1);
    let c = b64(n +% 2);
    let d = b64(n +% 3);
    let e = b64(n +% 4);
    s.park();
    let r = if n > 0 { big[s, al](n -% 1) } else { 0 };
    mix(mix(r, r64(&a)), mix(mix(r64(&b), r64(&c)), mix(r64(&d), r64(&e))))
}
fn wide[s: Park, al: Alloc](n: Int) -> Int {
    let v = mv(n);
    s.park();
    let r = if n > 0 { wide[s, al](n -% 1) } else { 0 };
    mix(r, rv(&v))
}
fn frames[al: Alloc]() -> Int {
    let res = 0;
    with s = Sched(queue(), 0) {
        let acc = starts[s]();
        let acc = mix(acc, small[s, al](2));
        res = mix(acc, big[s, al](2))
    };
    let ar = arena[al]();
    with s = Sched(queue(), 0) {
        res = with ar { mix(res, mix(big[s, ar.alloc](2), wide[s, ar.alloc](2))) }
    };
    destroy ar;
    let p = pool[al]();
    with s = Sched(queue(), 0) {
        res = with p { mix(res, small[s, p.alloc](2)) }
    };
    destroy p;
    with c = Count[al] {
        with s = Sched(queue(), 0) {
            res = mix(res, small[s, c](2))
        }
    };
    res
}
// tasks of an executor of the program's own, their frames from its slots table's backing
effect Ex { once op yld() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
    once yld() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
fn tasks[al: Alloc, th: Threads]() -> Int {
    let got = atomic(0);
    with ex = Exec[th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let a = b16(1);
            ex.yld();
            let o = fetch_add(&got, r16(&a), SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            let a = b64(2);
            let b = b64(3);
            ex.yld();
            let o = fetch_add(&got, mix(r64(&a), r64(&b)), SeqCst);
            ()
        })
    };
    atomic_load(&got, SeqCst)
}
// a `dyn` call's frame
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int, mut q: Queue[Unit, linear]) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
fn dyns[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x) };
    with c = Count[al] { with g = Sum(0, queue()) { f[g, c](1) } };
    destroy f;
    0
}
// two allocations on one line; a closure that allocates; a generic function's two instances
fn twice[al: Alloc]() -> Int {
    let a = new[al] B4 { a: 1, b: 2, c: 3, d: 4 }; let b = new[al] B4 { a: 5, b: 6, c: 7, d: 8 };
    let r = mix(a.a, b.b);
    destroy a;
    destroy b;
    r
}
fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }
fn closures[al: Alloc, fr: Free]() -> Int {
    let c = |x: Int| -> Int { let b = new[al] B4 { a: x, b: x, c: x, d: x }; let r = b.c; destroy b; r };
    apply(c, 3)
}
fn pick<T: copy>(a: T, b: T, first: Bool) -> T { if first { a } else { b } }
// block moves: fields, stores through a pointer, arguments in memory, a `put_bytes`
fn moves[al: Alloc, pn: Panic]() -> Int {
    let a = b16(5);
    let b = a;
    let m = m16(6);
    let h = HM { t: 1u8, m: m };
    let p: Ptr[_] B16 = alloc_raw<B16>[al](1usize);
    let q: Ptr[_] M16 = alloc_raw<M16>[al](1usize);
    let r = unsafe {
        ptr_write(p, b);
        ptr_write(q, h.m);
        let qr = ptr_ref(q);
        let r = mix(r16(ptr_ref(p)), array_get(&qr.a, 0usize));
        free_raw[al](p, 1usize);
        free_raw[al](q, 1usize);
        r
    };
    let r = mix(r, mix(rm8(m8(7)), rm16(m)));
    let bs: Array[4] u8 = array_repeat(0u8, 4);
    let src: Array[2] u8 = array_repeat(0u8, 2);
    put_bytes[pn](array_view_mut(&mut bs), 1usize, array_view(&src));
    let c = pick<B16>(a, b, false);
    mix(mix(r, r16(&a)), mix(pick<Int>(1, 2, true), r16(&c)))
}
fn main[al: Alloc, fr: Free, pn: Panic, th: Threads]() -> Int {
    let r = mix(frames[al](), mix(tasks[al, th](), dyns[al, fr]()));
    mix(r, mix(mix(twice[al](), closures[al, fr]()), moves[al, pn]()))
}
