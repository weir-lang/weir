// corpus.md §5.D.1 R-callback-ambient-result-in-with ❌ R-DropRow
// The `_` of a callback parameter's type is the caller's ambient region at `serve`'s entry, not the region a later `with frame` activates: `handle()` called inside `with frame` returns a `Box[_] Reply` in `main`'s `heap`, which `serve` cannot free without a `Free` (its `al` serves its region parameter `s`, decision 637) (decision 377; found elaborating tutorial lesson 13 with a plain callback). Read as `Box[frame] Reply`, `destroy reply` was accepted and freed a heap box with the arena's `Free` (ambient monitor). Here `serve`'s `al` serves its region parameter `s`, which `main` binds to the heap, so the unchecked run frees correctly (decision 637).
//~ ERROR R-DropRow @10
struct Reply: destruct { code: Int }
fn serve<s: region>[al: Alloc[s]](handle: fn() -> Box[_] Reply) -> Int {
    let frame = arena[al]();
    with frame {
        let reply = handle();
        let c = reply.code;
        destroy reply;
        c
    }
}
fn main[al: Alloc]() -> Int {
    serve[al](|| -> Box[_] Reply { new[al] Reply { code: 7 } })
}
