// corpus.md §5.K.47 R-with-owner-field-region-ends-kernel ❌ R-Escape: the region a handler's owner field owns ends with its `with`, so a `Ref` into it outlives that region there and is used after it
// The instance binds the region of the arena moved into its owner field (R-Home clause 15, R-Escape clause 5): `r` may be used inside the `with` (A-with-owner-field-ref-kernel) but names a region that ends at the `with`'s exit (line 11) and depends on the instance after it (line 12); unchecked, `finally` destroys the arena and the read trips region-liveness. Decision 8910.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct N: forget copy { key: Int }
effect G { tail op get() -> Int; }
handler W(o: Arena) for G { tail get() { 1 } finally { let o = self.o; destroy o; } }
fn main[alloc: Alloc]() -> Int {
    let o = arena[alloc](); let r = alloc_ref(o, N { key: 3 });
    let x = with k = W(o) { k.get() };
    x +% (*r).key
}
