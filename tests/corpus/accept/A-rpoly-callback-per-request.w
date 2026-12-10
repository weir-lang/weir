// corpus.md §5.D.1 A-rpoly-callback-per-request ✅ R-Home
// `handle_conn` takes a region-polymorphic callback `route: for<r: region> fn[a: Alloc[r]](&Req[r]) -> Resp[r]` and calls it in a fresh arena `req_arena` per iteration (`spikes/surface/server.weir`), releasing the arena at each iteration (value 499).
//~ OUTCOME value 499
struct Num: forget { v: Int }
struct Req: forget { path: Ref[home] Num, keep_alive: Bool }
struct Resp: forget { status: Int, body: Box[home] Num }
fn handle_conn[al: Alloc](route: for<r: region> fn[a: Alloc[r]](&Req[r]) -> Resp[r]) -> Int {
    let i = 1;
    let total = 0;
    loop {
        let req_arena = arena[al]();
        let keep = with req_arena {
            let req = Req { path: alloc_ref(req_arena, Num { v: i }), keep_alive: i < 2 };
            let resp = route[req_arena.alloc](&req);
            total = total +% resp.status +% resp.body.v;
            destroy resp;
            req.keep_alive
        };
        if keep {
            i = i +% 1
        } else {
            break total
        }
    }
}
fn main[al: Alloc]() -> Int {
    handle_conn[al](for<r: region>[a: Alloc[r]] |req: &Req[r]| -> Resp[r] {
        Resp { status: 200, body: new[a] Num { v: req.path.v +% 48 } }
    })
}
