// corpus.md §5.K.50 R-dyn-unchecked-capture-layout ❌ W-Type: an unrelated `let`; unchecked, a `dyn` box's block takes a word per capture, so its allocator is handed 16 bytes for one capture
// (kills `src/interp.rs:2489:26: replace += with *= in M<'a, 'p, 't>::eval`) With no checked types, `Index::dyn_layout` lays out the literal's number and one `{error}` word per capture (A-dyn-alloc-layout pins the checked layouts). The mutant counts no capture, and `Sized` loops on the 8-byte request.
//~ ERROR W-Type @7
//~ UNCHECKED outcome
handler Sized[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { if l.size == 16usize { up.alloc(l) } else { loop {} } } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    with t = Sized[al] {
        let c = 3;
        let f = dyn[t] |x: Int| -> Int { x +% c };
        let r = f(4);
        destroy f;
        r
    }
}
