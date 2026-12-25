// Exports called from threads C starts and before the program starts (tests/native/link.rs)
static thread mine: Int;
export "C" fn work[a: Alloc[heap]](n: Int) -> Int {
    let b = new[a] (n);
    let c = new[a] (array_repeat(*b, 64));
    let v = *c;
    let s = *b +% array_get(&v, 63usize);
    unsafe { ptr_write(mine(), ptr_read(mine()) +% 1) };
    destroy[a] c;
    destroy[a] b;
    s
}
export "C" fn boot[a: Alloc[heap], cpu: Cpu](n: Int) -> Int { let b = new[a] (n); let m = *b; destroy[a] b; if cpu.avx2() { m +% 100 } else { m } }
extern "C" fn c_run(k: Int) -> Int with { block } link "thr_run";
extern "C" fn c_early() -> Int with { block } link "thr_early";
effect Lib { tail op run(k: Int) -> Int; tail op early() -> Int; }
handler L for Lib link shared { tail run(k: Int) { c_run(k) } tail early() { c_early() } }
handler M for Lib model shared { tail run(k: Int) { 0 } tail early() { 0 } }
fn main[l: Lib]() -> Int { let n = l.run(1) *% 1000 +% l.early(); n +% unsafe { ptr_read(mine()) } }
