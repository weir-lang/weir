// corpus.md §5.D.1 R-rpoly-callback-own-region-destroyed ❌ R-Escape: R-rpoly-callback-region-mismatch with `f[a2.alloc](&req)`: `r` is `a2` at both, and the `Resp[a2]` is read after `destroy a2`
// Decision 12871 (review of decision 12709). The instantiation is the one the types say, so `region-identity` stays silent; the result depends on `a2` (R-Escape at the read and at `forget`), and unchecked the run reads the arena box after its region is released (region-liveness monitor).
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ UNCHECKED violation region-liveness
struct Req: forget { p: Ref[home] Int }
struct Resp: forget { b: Box[home] Req }
fn run[al: Alloc](f: for<r: region> fn[a: Alloc[r]](&Req[r]) -> Resp[r]) -> Int {
    let a1 = arena[al]();
    let a2 = arena[al]();
    let req = Req { p: alloc_ref(a2, 9) };
    let resp = with a2 { f[a2.alloc](&req) };
    destroy a2;
    let v = *resp.b.p;
    forget resp;
    destroy a1;
    v
}
fn main[al: Alloc]() -> Int {
    run[al](for<r: region>[a: Alloc[r]] |req: &Req[r]| -> Resp[r] {
        Resp { b: new[a] Req { p: req.p } }
    })
}
