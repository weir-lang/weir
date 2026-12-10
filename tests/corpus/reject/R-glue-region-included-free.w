// corpus.md §5.K.168 R-glue-region-included-free ❌ R-DropRow: `kill`'s only capability is an `F2[heap]`, whose effect includes `Free`, and `G`'s glue takes `f: Free[heap]`, which only an `Alloc` or `Free` serving `heap` serves
// Decision 2822 (hole). The checker took the `F2` capability, which includes `Free` and carries `heap`, for the glue's `Free[heap]`; the run time gives an `F2` instance no region, finds none, and fires `ambient`.
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
// Accepted at ab613238 (`violation[ambient]` explored; outside the native slice, `no `Free` capability for drop of `G``).
effect F2 : Free { tail op note() -> Unit; }
handler H2[up: Free] for F2 region up { tail free(p: Mem[_]) { event("f2"); up.free(p) } tail note() { () } }
struct G: destruct { n: Int } drop[f: Free[heap]] { event("g") }
fn kill(g: G) -> Unit { destroy g }
fn main[fr: Free]() -> Int {
    let g = G { n: 1 };
    with f2 = H2[fr] { kill(g) };
    0
}
