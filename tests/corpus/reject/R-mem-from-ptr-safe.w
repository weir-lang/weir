// corpus.md §5.W.2 R-mem-from-ptr-safe ❌ R-UnsafeScope: `mem_from_ptr`, `mem_into_ptr`, `mem_ptr` and the `Layout` constructors are `unsafe` built-ins

// Making a block of an address asserts the caller owns it and hands it out once; making a `Layout` chooses a request; both are `unsafe` code's obligations, which the `raw` monitor checks (decision 653). Static only.
//~ ERROR R-UnsafeScope @8
//~ ERROR R-UnsafeScope @9
//~ ERROR R-UnsafeScope @10
handler Own(mut buf: &mut Slice u8) for Alloc {
    tail alloc(l: Layout) { let b = layout_of<Int>(); mem_from_ptr(unsafe { bytes_storage(&mut *self.buf) }, l.size) }
    tail free(m: Mem[_]) { let p = mem_into_ptr(m); () }
    tail resize(m: &mut Mem[_], l: Layout) { let p = mem_ptr(&*m); () }
}
fn main() -> Int { 0 }
