// corpus.md §5.S.2 R-handle-mut-local-rr-alias-copy-handed ❌ W-Type: a local alias `hh = x` of `x = &rb`, `rb = &b`: the payload's `&mut` is copied out through `hh` and handed by `&mut q` to `wmm`, then read through `x` (WriteAudit m1-local-rr)
// Copying an `&mut` out of storage reached past a handle is W-Type (decision 82, K1; decision 7713), through any alias of the path. Unchecked, frozen-referent reports the read. Neighbour: A-loan-local-rr-copy-mut-handed-reader. WriteAudit p2 and p2b are R-loan-received-handle-copy-mut-let-bound and -reborrowed.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wmm(m: &mut &mut Int) -> Unit { **m = 5 }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b; let x = &rb; let v = { let hh = x; let q = (**hh).r; wmm(&mut q); *(**x).r }; destroy b; v }
