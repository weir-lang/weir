// corpus.md §5.S.2 R-loan-local-rr-copy-mut-handed ❌ W-Type: a local `x = &rb`, `rb = &b` holding an `Rc` whose payload's `&mut` is copied out through `x` and handed by `&mut q` to `wmm`; read through `x` after (hole 7680)
// The callee writes `*q`, reached through both shared loans `q` holds, `&rb` and `&b`: they end once the call has taken its operands, where `*q`'s write lands (`loan_place`, the place route's landing), and the read through `x` after is R-Loan. Before, the deferred end landed on what `q`'s own loan `&rb` points to by type (`write_behind`), which a write through an `&mut Int` never enters, and ended nothing. Unchecked, frozen-referent reports the read. Found by the closure-record matrix (rows `local-rr-*-mq-byname-after`). Imported from Walked7680 under decision 7711: the kernel rejects the copy `q = (**x).r` itself, an `&mut` copied out of storage reached past a handle (K1), before R-Loan's walked loans are asked; unchecked, frozen-referent still reports the read.
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wmm(m: &mut &mut Int) -> Unit { **m = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let x = &rb;
    let v = {
        let q = (**x).r;
        wmm(&mut q);
        *(**x).r
    };
    destroy b;
    v
}
