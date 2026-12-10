// corpus.md §5.S.2 R-store-received-handle-copy-mut-chain ❌ W-Type, R-Store: `ws(m, &mut k)`, `m = &mut q`, `q` a copy of a received handle's payload `&mut &mut Int`, stores a borrow of `f`'s local `k` where the payload points; `main` reads it after `f` returned (decision 7681)
// The entry loan of `*x` that `q` holds ends once the call has taken its operands (hole 7680), but the callee's write-back still lands where `q` points, the caller's `p`: storing `&mut k` there is R-Store at `f`'s exit. The guard of A-loan-received-handle-copy-mut-depth3-unread, whose callee can store no such borrow. Unchecked, borrow-liveness reports the read of `k` after its scope. Imported from Walked7680 under decision 7711: the kernel also rejects the copy `q = (*x).r` itself, an `&mut &mut Int` copied out of storage reached past a handle (K1); the store stays R-Store, and unchecked, borrow-liveness still reports the read.
//~ ERROR W-Type @10
//~ ERROR R-Store @12
//~ UNCHECKED violation borrow-liveness
struct S4: forget { r: &mut &mut Int }
fn ws(m: &mut &mut &mut Int, k: &mut Int) -> Unit { **m = k }
fn f(x: &Rc[heap] S4) -> Int {
    let k = 7;
    let q = (*x).r;
    let m = &mut q;
    ws(m, &mut k);
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let p = &mut n;
    let b = rc[al](S4 { r: &mut p });
    let v = f(&b);
    let w = **(*b).r;
    destroy b;
    v +% w
}
