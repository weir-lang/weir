// corpus.md §5.R.8 A-fs-inode-order-par ✅ R-Path: two tasks on two threads each make a directory in a different parent, and the inode numbers `op_statat` reads back show which ran first, so both orders are outcomes; under sleep sets each creation reads and advances the tree's inode counter (systems.md §27.3), so the two do not commute and the reduced exploration reaches both, as the unreduced one does
// World: the simulated tree, root 1, `a` 2, `b` 3. The value is `a/x`'s inode number then `b/y`'s, in decimal places.
//~ OUTCOMES value 45 | value 54

// --- shared setup ---
effect Mk {
    tail op mk_x() -> Result<Unit, Int>;
    tail op mk_y() -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Two[sy: Sys, th: Threads](s: Slots[Unit, once], d: &Fd, x: &Slice u8, y: &Slice u8) for Mk shared strict cross {
    tail mk_x() { sys_run[sy](op_mkdirat(self.d, self.x, 0o755)) }
    tail mk_y() { sys_run[sy](op_mkdirat(self.d, self.y, 0o755)) }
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
fn ino[sy: Sys, p: Panic](d: &Fd, path: &Slice u8) -> Int {
    let rec: Array[128] u8 = array_repeat(0u8, 128);
    match sys_run[sy](op_statat(d, path, 0, array_view_mut(&mut rec))) {
        Ok(n) => wrap<u64, Int>(load_le<u64>[p](array_view(&rec), 24usize)),
        Err(e) => 0 -% e
    }
}
// --- case ---
fn main[sy: Sys, th: Threads, al: Alloc, p: Panic]() -> Int {
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let ax: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut ax), 0, "a/x");
    let by: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut by), 0, "b/y");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let ma = sys_run[sy](op_mkdirat(&d, array_view(&a), 0o755));
            let mb = sys_run[sy](op_mkdirat(&d, array_view(&b), 0o755));
            with ex = Two[sy, th](slots[al](), &d, array_view(&ax), array_view(&by)) {
                ex.spawn(|| -> Unit { let r = ex.mk_x(); () });
                ex.spawn(|| -> Unit { let r = ex.mk_y(); () });
                ()
            };
            let r = ino[sy, p](&d, array_view(&ax)) *% 10 +% ino[sy, p](&d, array_view(&by));
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
