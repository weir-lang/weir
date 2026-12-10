// Comm copies: a frame driven from several threads keeps its per-drive fields per thread
// (`weir_rt_comm`). Only `par` branches on started threads (`i > 0`) drive `Exec`'s tasks, so each
// `give`/`give32` clause runs there and its `resume` writes the vector result into that thread's
// copy of the frame's result field (`s.res.<ty>`), which the task then reads through a borrow.
// (A branch performing an op itself cannot reach the field: a `tail` op's result is a plain return
// value, and a suspending op through a capability bound outside the branch is R-Par.)
// `givep`/`giveq` resume with a `P` (`align(128)`) and a `Q` (`align(4096)`), so the frame, and each
// thread's copy of it, is 4096-aligned, and `rp`/`rq` load them whole at `align 128`/`align 4096`.
// Value 657045564 on every backend, threaded and under `--sequential-par`.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn rd64(x: &Simd[64] u8) -> Int { from<u8, Int>(simd_lane(*x, 63usize)) *% 1000 +% from<u8, Int>(simd_lane(*x, 0usize)) }
fn rd32(x: &Simd[8] f32) -> Int { sat<f32, Int>(simd_lane(*x, 7usize)) *% 1000 +% sat<f32, Int>(simd_lane(*x, 0usize)) }
fn v64(k: Int) -> Simd[64] u8 { simd_with_lane(simd_splat<Simd[64] u8>(wrap<Int, u8>(k)), 63usize, wrap<Int, u8>(k +% 100)) }
fn v32(k: Int) -> Simd[8] f32 { simd_with_lane(simd_splat<Simd[8] f32>(nearest<Int, f32>(k)), 7usize, nearest<Int, f32>(k +% 200)) }
struct P: forget copy align(128) { t: u8, x: Int }
struct Q: forget copy align(4096) { t: u8, x: Int, y: u8 }
fn mp(k: Int) -> P { P { t: wrap<Int, u8>(k), x: k *% 7 } }
fn mq(k: Int) -> Q { Q { t: wrap<Int, u8>(k), x: k *% 11, y: wrap<Int, u8>(k +% 3) } }
fn rp(x: &P) -> Int { let c = *x; mix(c.x, from<u8, Int>(c.t)) }
fn rq(x: &Q) -> Int { let c = *x; mix(c.x, from<u8, Int>(c.y)) }
effect Ex {
    once op give(k: Int) -> Simd[64] u8;
    once op give32(k: Int) -> Simd[8] f32;
    once op givep(k: Int) -> P;
    once op giveq(k: Int) -> Q;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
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
fn main[th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Exec[th](slots[al]()) {
        for j in 0..4 {
            ex.spawn(|| -> Unit {
                let r = ex.give(60 +% j);
                let q = ex.give32(70 +% j);
                let a = ex.givep(80 +% j);
                let b = ex.giveq(90 +% j);
                let o = fetch_add(&got, mix(mix(rd64(&r), rd32(&q)), mix(rp(&a), rq(&b))), SeqCst);
                ()
            })
        };
        ()
    };
    atomic_load(&got, SeqCst)
}
