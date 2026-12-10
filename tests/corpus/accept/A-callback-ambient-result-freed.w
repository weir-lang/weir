// corpus.md §5.D.1 A-callback-ambient-result-freed ✅ R-DropRow
// R-callback-ambient-result-in-with with a `Free` for `serve`'s entry ambient region: the `Box[_] Reply` the callback returns inside `with frame` is in `main`'s `heap`, and `destroy reply` frees it there (decision 377; value 7).
//~ OUTCOME value 7
struct Reply: destruct { code: Int }
fn serve[al: Alloc, fr: Free](handle: fn() -> Box[_] Reply) -> Int {
    let frame = arena[al]();
    with frame {
        let reply = handle();
        let c = reply.code;
        destroy reply;
        c
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    serve[al, fr](|| -> Box[_] Reply { new[al] Reply { code: 7 } })
}
