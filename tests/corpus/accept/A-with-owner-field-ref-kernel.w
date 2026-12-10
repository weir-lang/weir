// corpus.md §5.K.47 A-with-owner-field-ref-kernel ✅ R-Home: a handler's owner field owns the instance's `_` (R-Home clause 15), so the arena moved into it is the region its `Ref[_]` field points into, and `finally` reads through `self.r` before it moves the owner out
// The owner argument `o` brings its brand, which fixes `_` for the `Ref[_] N` field too; `r`, taken from `o` before the move, depends on the instance's region, which the instance now binds, not on the moved `o`. `KW.check` gave the field `Arena[_]` with `_` unfixed and reported W-Type at the `with` (model-gen-diff seed 14619, decision 8910). Value 6.
//~ OUTCOME value 6
struct N: forget copy { key: Int }
effect G { tail op get() -> Int; }
handler W(r: Ref[_] N, o: Arena) for G {
    tail get() { (*self.r).key }
    finally { let k = (*self.r).key; let o = self.o; destroy o; event("W") }
}
fn main[alloc: Alloc]() -> Int {
    let x = {
        let o = arena[alloc]();
        let r = alloc_ref(o, N { key: 5 });
        with k = W(r, o) { k.get() }
    };
    x +% 1
}
