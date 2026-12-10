// corpus.md §5.D.1 A-callback-rpoly-result-in-with ✅ R-Home
// R-callback-ambient-result-in-with with a region-polymorphic callback: `handle[frame.alloc]()` fixes `r` to `frame`, so the reply is a `Box[frame] Reply` the arena reclaims (decision 377; value 7).
//~ OUTCOME value 7
struct Reply: destruct { code: Int }
fn serve[al: Alloc](handle: for<r: region> fn[a: Alloc[r]]() -> Box[r] Reply) -> Int {
    let frame = arena[al]();
    with frame {
        let reply = handle[frame.alloc]();
        let c = reply.code;
        destroy reply;
        c
    }
}
fn main[al: Alloc]() -> Int {
    serve[al](for<r: region>[a: Alloc[r]] || -> Box[r] Reply { new[a] Reply { code: 7 } })
}
