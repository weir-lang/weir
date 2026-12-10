// corpus.md §5.K.68 R-region-abort-value-owner-ends-kernel ❌ R-HandOut: `abort(b)` carries a `Box[o] R` out of the clause, ending the scope of `o`, which owns its region
// An `abort` value leaves every scope of the clause, so its type may not name a region one of them owns (`handed_value`; decisions 3570, 3660). The model typed it as written, and the `with` body's value then disagreed with it (W-Type).
//~ ERROR R-HandOut @10
struct R: destruct { f0: Int }
effect E { fallible op stop() -> Int; }
handler H[rt: Alloc] for E {
    fallible stop() {
        let o = arena[rt]();
        let b = with o { new[o.alloc] R { f0: 3 } };
        abort(b)
    }
}
fn main[rt4: Alloc, rt5: Free]() -> Int {
    let v = with h = H[rt4] { h.stop(); new[rt4] R { f0: 1 } };
    destroy v;
    0
}
