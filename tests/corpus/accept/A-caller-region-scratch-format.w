// corpus.md §5.D.1 A-caller-region-scratch-format ✅ R-Home
// `respond` formats into a local `scratch` arena while reading `resp: &Resp[caller]` in the caller's ambient region (`caller`, design decision 47; value 207, trace `write`).
//~ OUTCOME value 207
//~ TRACE write
struct Resp: forget { status: Int, body: Ref[home] Int }
struct Blob: forget { n: Int }
fn emit<o: region>[a: Alloc[o]](v: &Resp[caller], out: &mut Int) -> Box[o] Blob {
    *out = v.status +% *v.body;
    new[a] Blob { n: *out }
}
fn respond<b: region>[al: Alloc[b]](resp: &Resp[caller]) -> Int {
    let scratch = arena[al]();
    let total = with scratch {
        let out = 0;
        let b = emit[scratch.alloc](resp, &mut out);
        let n = b.n;
        destroy b;
        n
    };
    event("write");
    total
}
fn main[al: Alloc]() -> Int {
    let req_arena = arena[al]();
    let r = Resp { status: 200, body: alloc_ref(req_arena, 7) };
    respond[al](&r)
}
