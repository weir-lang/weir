// corpus.md §5.W.3 R-dyn-writes-past-handle-fact ❌ R-Dyn, R-EntryFact: a boxed closure an op calls writes the node of the handle it is handed
//~ ERROR R-Dyn @11
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
struct Node: forget copy { v: Int }
effect Go { tail op go() -> Unit; }
fn need(x: Int) -> Int requires x < 10 { x }
handler W1<S: forget portable owned>(b: &Box[heap] dyn fn(&S) -> Unit, s: &S) for Go shared { tail go() { let b = self.b; b(self.s) } }
fn main[al: Alloc, fr: Free]() -> Int {
    let acc = 0; let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let a2 = arena[al](); let z = alloc_ref(a2, Node { v: 1 });
    let bx = dyn[al] |q: &Ref[a] Node| -> Unit { (**q).v = 99 }; let p = &*y;  with g = W1<Ref[a] Node>(&bx, &y) { if p.v < 10 { g.go(); acc = need(p.v); } else { () };  };
     destroy bx; acc
}
