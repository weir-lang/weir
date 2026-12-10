// corpus.md §5.C R-closure-own-cap-shield-cancel ❌ W-ExplicitDrop: a closure written inside `shield` and handed to a callee waits through its own `Io` parameter, which the callee supplies from a cancelling handler of its own: the wait keeps its A edge in the body
// `shield` covers capabilities bound outside it, and a closure's own parameter is bound by each call, here to `run`'s `Cancel`, whose `cancel k` unwinds the body past `g` (explicit-drop monitor; hole at 78b8c69d, decision 1023: the parameter was bound at `outer`, below the shield).
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
handler Cancel[al: Alloc] for Io { once readable() cont k { cancel k; 0 } }
fn run[al: Alloc](f: fn[i: Io]() -> Int) -> Int { with l = Cancel[al] { f[l]() } }
fn main[al: Alloc]() -> Int {
    shield {
        run[al](fn[i: Io] || -> Int { let g = Guard {}; i.readable(); destroy g; 2 })
    }
}
