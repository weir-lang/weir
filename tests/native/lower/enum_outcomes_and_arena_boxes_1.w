// Replaces tests/native.rs `enum_outcomes_and_arena_boxes_differential`.
struct G: destruct { tag: Str } drop { event(self.tag) }
enum E: destruct { Full(G, Int), Empty }
struct BoxedE: destruct { inner: E }
effect Poke { tail op flip() -> Int; }
handler H(st: E) for Poke {
    tail flip() {
        let prev = match &self.st { Full(_, n) => *n, Empty => 0 };
        prev
    }
    finally {
        let s = self.st;
        destroy s
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a {
        new[a.alloc] BoxedE {
            inner: if coin() { Full(G { tag: "box_g" }, 10) } else { Empty }
        }
    };
    let v = with h = H(Full(G { tag: "st_g" }, 5)) { h.flip() };
    destroy b;
    v
}

//> outcome: value 5
//> trace: st_g
