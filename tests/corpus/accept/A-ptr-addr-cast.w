// corpus.md §5.V A-ptr-addr-cast ✅ R-Provenance: `ptr_addr` is a pointer's address as a number, 0 for null, and `ptr_cast` a foreign pointer at another pointee; both are safe, and a pointer cast back to its slot's type reaches it again (clause 5)
// `odd` is a `Ptr[foreign] u64` at an address no `u64` has: making one is no fault, an access through it would be.
//~ OUTCOME value 1125
struct Head: forget { size: u32, next: Ptr[foreign] u8 }
static head: Head;
fn main() -> Int {
    let p = head();
    let bytes = ptr_cast<u8>(p);
    let same = if ptr_addr(bytes) == ptr_addr(p) { 1 } else { 0 };
    let odd = ptr_cast<u64>(ptr_offset(bytes, 1usize));
    let off = wrap<usize, Int>(ptr_addr(odd) -% ptr_addr(p));
    let back = ptr_cast<Head>(bytes);
    unsafe { let h = ptr_mut(back); (*h).size = 5u32 };
    let null = ptr_null<u8>();
    let h = unsafe { ptr_ref(p) };
    let empty = if ptr_is_null((*h).next) { wrap<usize, Int>(20usize +% ptr_addr(ptr_cast<Int>((*h).next)) -% ptr_addr(null)) } else { 0 };
    same *% 1000 +% off *% 100 +% empty +% from<u32, Int>((*h).size)
}
