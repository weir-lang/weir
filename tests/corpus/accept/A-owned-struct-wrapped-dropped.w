// corpus.md §5.K.4 A-owned-struct-wrapped-dropped ✅ R-Home: a struct owning its home, inside an `Option`, an array or another struct, is dropped, destroyed or taken out again: its home goes with it
// Its type names the region of the arena moved into it, whose local reads as moved, so no such value could end (decision 15985).
//~ OUTCOME value 8
//~ TRACE free, free, array, inside, free, free
struct Q: forget copy { x: Int }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Own: forget { h: Option<Ref[home] Q>, a: Arena }
struct In<X>: forget { x: X, n: Int }
fn own[t: Alloc](n: Int) -> Option<Int> { let s = arena[t](); let r = alloc_ref(s, Q { x: n }); let z = Some<Own[s]>(Own { h: Some<Ref[s] Q>(r), a: s }); match z { Some(o) => match o.h { Some(q) => Some<Int>((*q).x), None => None<Int>() }, None => None<Int>() } }
fn main[al: Alloc]() -> Int { with t = Bk[al]("free") {
    { let s = arena[t](); let r = alloc_ref(s, Q { x: 9 }); let z = Some<Own[s]>(Own { h: Some<Ref[s] Q>(r), a: s }); () };
    { let s = arena[t](); let r = alloc_ref(s, Q { x: 9 }); let z = [Own { h: Some<Ref[s] Q>(r), a: s }]; destroy z; event("array") };
    { let s = arena[t](); let r = alloc_ref(s, Q { x: 9 }); let z = In<Own[s]> { x: Own { h: Some<Ref[s] Q>(r), a: s }, n: 1 }; event("inside") };
    match own[t](8) { Some(n) => n, None => 0 }
} }
