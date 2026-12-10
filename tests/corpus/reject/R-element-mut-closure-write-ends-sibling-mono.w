// corpus.md §5.K.33 R-element-mut-closure-write-ends-sibling-mono ❌ R-Loan: the hand-monomorphised `R-element-mut-closure-write-ends-sibling`
// The element range `bmc` returns depends on the storage the argument's place reaches by type (`*v`), not on what its elements borrow (decision 644's substitution-oracle fix, R-ShapeStable), so the verdict is the generic case's: the closure's write through `x` may write what `y` reaches through its element, and ends its loan (decision 740; Known gaps "Element pointees"). Static only.
//~ ERROR R-Loan @21
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn bmut<r: region>(v: &mut Buf<&mut Int>[r], i: usize) -> &mut {v[i]} &mut Int requires i < v.len {
    unsafe { ptr_mut(ptr_offset(v.data, i)) }
}
fn bmc<r: region>[p: Panic](v: &mut Buf<&mut Int>[r], i: usize) -> &mut {v[i]} &mut Int {
    if i < v.len { bmut(&mut *v, i) } else { p.panic("index out of bounds") }
}
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let p = 1;
    let q = 2;
    let v = buf_with_capacity<&mut Int>[a](2usize);
    buf_push<&mut Int>[a](&mut v, &mut p);
    buf_push<&mut Int>[a](&mut v, &mut q);
    let x = bmc[pn](&mut v, 0usize);
    let y = bmc[pn](&mut v, 1usize);
    let c = || -> Unit { **x = 5; };
    c();
    **y = 6;
    destroy[f] v;
    p +% q
}
