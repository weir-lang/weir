// corpus.md §5.K.207 R-spawn-callee-task-in-a-loop ❌ R-Spawn: in a loop, a function that spawns a reader of a node and writes behind its `S` is given one handle as both
// How the call reads the signature is of the walk that is judged, not of the ones that settle the loop.
//~ ERROR R-Spawn @42
//~ UNCHECKED violation noalias
effect Tasks {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) {   slot_push_ready(self.s, task(f))   }
    finally {  
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
      }
}
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) {   (**s).v = 9   } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared {
    tail go() {   with c = canon Cell<S> { c.bump(self.s) }   }
}
fn x<S: forget portable owned canon(Cell)>[th: Threads, al: Alloc](p: &Node, s: &S) -> Unit {  
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*p).v; () });
        with g = W<S>(s) { g.go() }
    }
  }
fn main[th: Threads, al: Alloc]() -> Int {
loop { break {let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    x<Ref[a] Node>[th, al](&*y, &y);
    1} }
}
