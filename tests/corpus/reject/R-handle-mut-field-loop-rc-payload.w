// corpus.md §5.S.2 R-handle-mut-field-loop-rc-payload ❌ W-Type: R-handle-mut-field-loop-shared-write at `go<S2>(&*b)`, the `Rc` payload's `&mut n` field written through `&mut y.[f]` while `s = &*(*b).r` is live (HuntK HOLE-1, r05)
// `&mut y.[f]` dereferences `y: &T`, a shared borrow (W-Type clause 15, fb60f3496); here the field it lends holds the `&mut` an `Rc` payload holds, so the write lands where `s` points. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-field-loop-exclusive.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
effect Poke<Self_> { tail op poke(p: &mut Self_) -> Unit; }
handler PokeM for Poke<&mut Int> { tail poke(p: &mut &mut Int) { **p = 5 } }
canon Poke<&mut Int> = PokeM;
struct S2: forget { r: &mut Int }
fn go<T: reflect struct(Poke)>(y: &T) -> Unit {
    comptime for f in fields<T>() { with h = canon Poke<f> { h.poke(&mut y.[f]) }; };
}
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let s = &*(*b).r; go<S2>(&*b); let v = *s; destroy b; v }
