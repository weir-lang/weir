// corpus.md §5.D.1 R-rpoly-callback-region-mismatch ❌ R-Home
// Calling `f: for<r: region> fn[a: Alloc[r]](&Req[r]) -> Resp[r]` with `a1.alloc` (serving `a1`) and `&req` (in `a2`) is rejected by R-Home: `a1.alloc` fixes `r` to `a1` while `&req` is in `a2` (region-liveness monitor when `a1` is destroyed before reading the returned `Resp`).
//~ ERROR R-Home @11
//~ UNCHECKED violation region-identity
struct Req: forget { p: Ref[home] Int }
struct Resp: forget { b: Box[home] Req }
fn run[al: Alloc](f: for<r: region> fn[a: Alloc[r]](&Req[r]) -> Resp[r]) -> Int {
    let a1 = arena[al]();
    let a2 = arena[al]();
    let req = Req { p: alloc_ref(a2, 9) };
    let resp = with a1 { f[a1.alloc](&req) };
    destroy a2;
    let v = *resp.b.p;
    forget resp;
    v
}
fn main[al: Alloc]() -> Int {
    run[al](for<r: region>[a: Alloc[r]] |req: &Req[r]| -> Resp[r] {
        Resp { b: new[a] Req { p: req.p } }
    })
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
