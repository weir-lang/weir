// corpus.md §5.K.14 R-home-budget-pair ❌ R-Home, W-Type

// A `Buf` allocated through `p`, which serves the heap, fixes the ambient region of the call, so a `Ref` in arena `a` is an R-Home mismatch; a type error in a non-ambient argument is still reported.
//~ ERROR R-Home @14
//~ ERROR W-Type @15
//~ UNCHECKED ill-formed
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
handler Pool[up: Alloc] for Alloc shared region up { fallible alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn g(b: &mut Buf<Int>[_], y: Ref[_] Int, z: Int) -> Int { *y +% z }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with p = Pool[al] {
        let b = buf_with_capacity<Int>[p](1usize);
        let v = g(&mut b, alloc_ref(a, 3),
          true);
        destroy b;
        v
    }
}
//| use std::buf::{Buf};
//| handler Pool: shared for Alloc in up with up: Alloc { fallible fn alloc(l: Layout) { up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
//| fn g(b: &mut Buf<Int>, y: Ref<Int>, z: Int) -> Int with Panic { *y + z }
//| fn main() -> Int with Panic, Alloc {
//|     let a = arena();
//|     with p = Pool {
//|         let b: Buf<Int> = Buf::with_capacity[p](1);
//|         g(&mut b, alloc_ref(a, 3),
//|           true)
//|     }
//| }
