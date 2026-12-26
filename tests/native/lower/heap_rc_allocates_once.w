// One heap `Rc`: its cell comes from the root heap, and the last `destroy` frees it.
// Replaces tests/native.rs `heap_rc_allocates_once`.
fn main[al: Alloc, fr: Free]() -> Int {
    let r = rc[al](7);
    let v = *r;
    destroy r;
    v
}

//> outcome: value 7
//> trace:
