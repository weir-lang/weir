// corpus.md §5.K.53 A-layout-owner-budget-view-fields ✅ R-DropRow: a boxed struct's `alloc` is handed native's layout of a pool owner (40), an arena owner (48), a `&Slice u8` view (16) and a thin borrow (8) (trace `alloc, 40, free, alloc, 48, free, alloc, 16, free, alloc, 8, free`)
// `Index::layout` must equal native's: a `Pool` owner is `POOL_WORDS` words, an `Arena` owner `ARENA_WORDS`, a borrow of byte array or a slice a fat pointer and any other borrow a thin one. Each `new[t]` boxes a struct of one such field, and `alloc` reports the size.
//~ OUTCOME value 3
//~ TRACE alloc, 40, free, alloc, 48, free, alloc, 16, free, alloc, 8, free
struct P: destruct { p: Pool[Int] }
struct A: destruct { a: Arena }
struct V: forget { v: &Slice u8 }
struct R: forget { r: &Int }
fn mkv[t: Alloc](b: &Slice u8) -> Unit { let v = new[t] V { v: b }; destroy v }
fn say(n: usize) -> Unit { if n == 40usize { event("40") } else { if n == 48usize { event("48") } else { if n == 16usize { event("16") } else { if n == 8usize { event("8") } else { event("other") } } } } }
handler Trace[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); say(l.size); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    with t = Trace[al] {
        let p = new[t] P { p: pool[al]() };
        destroy p;
        let a = new[t] A { a: arena[al]() };
        destroy a;
        let bytes = array_repeat(0u8, 4);
        mkv[t](array_view(&bytes));
        let n = 2;
        let r = new[t] R { r: &n };
        let x = (*r).r;
        destroy r;
        *x +% 1
    }
}
