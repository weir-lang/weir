// corpus.md §5.K.168 A-glue-included-free-unnamed ✅ R-glue-region-included-free's neighbour: `G`'s glue takes `f: Free`, naming no region, which `kill`'s `F2` capability is one of (`effect F2 : Free`)
// Decision 2822. A glue parameter naming no region takes the first capability of its instance up to regions, whose effect is or includes its own (W-Cap clause 7), here and at run time: trace `g`.
//~ OUTCOME value 0
//~ TRACE g
effect F2 : Free { tail op note() -> Unit; }
handler H2[up: Free] for F2 region up { tail free(p: Mem[_]) { event("f2"); up.free(p) } tail note() { () } }
struct G: destruct { n: Int } drop[f: Free] { event("g") }
fn kill[x: F2](g: G) -> Unit { destroy g }
fn main[fr: Free]() -> Int {
    let g = G { n: 1 };
    with f2 = H2[fr] { kill[f2](g) };
    0
}
