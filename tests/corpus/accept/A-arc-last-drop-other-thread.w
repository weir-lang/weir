// corpus.md §5.D.2 A-arc-last-drop-other-thread ✅ The last `Arc` handle is dropped on another thread and its glue writes the payload: the last decrement acquires every earlier decrement's release (core.md §4 data-race edges; decision 776)
// Each `par` branch takes a clone out of the `Mutex`, reads it, and drops it; one branch then drops the stored original. Whichever drop is last runs the glue, which writes `self.v`. Without the acquire at the last decrement, the data-race monitor reports the glue's write racing with the other branch's read (checked by removing the edge). Value 0, trace `glue`, 16 paths clean.
//~ OUTCOME value 0
//~ TRACE glue
//~ EVERY value 0
effect E { tail op get() -> Int; }
struct S: destruct { v: Int } drop { self.v = 0; event("glue") }
handler C[th: Threads, al: Alloc, fr: Free, l: Lock] for E shared cross {
    tail get() { 0 }
    finally {
        let a = arc[al](S { v: 1 });
        let m = mutex<Option<Arc[_] S>>(Some<Arc[_] S>(a));
        par[th] i in 0..2 {
            let mine = l.with_lock(&m, |p: &mut Option<Arc[_] S>| -> Option<Arc[_] S> {
                match &*p { Some(x) => Some<Arc[_] S>(arc_clone(x)), None => None<Arc[_] S> }
            });
            match mine {
                Some(b) => { let v = (*b).v; destroy b },
                None => (),
            };
            l.with_lock(&m, |p: &mut Option<Arc[_] S>| -> Unit {
                match replace(p, None<Arc[_] S>) { Some(x) => destroy x, None => () }
            })
        };
        destroy m
    }
}
fn main[th: Threads, al: Alloc, fr: Free, l: Lock]() -> Int { with c = C[th, al, fr, l] { c.get() } }
