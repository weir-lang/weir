// corpus.md §5.K.155 A-loan-backing-mixed-owner-ended ✅ R-loan-backing-mixed-owner's neighbour: the borrow of `p` ends before the value holding the handed and the made arena is destroyed, or the handed arena is over the root's `Alloc`
// Decision 3080. `mixed` and `WG`'s glue read `*q` before destroying `s`, `K`'s clause too, handed an arena over `al` (a perform handing it one over `Tr` meets `K`'s hold on `p`, decision 2963); `held` keeps `q` across it, handed an arena over `al`, whose backing enters no instance (value 2).
//~ OUTCOME value 2
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Two: forget { a: Arena, b: Arena }
effect Use { tail op u(x: Arena) -> Int; }
handler K[p: Peek, al: Alloc] for Use { tail u(x: Arena) { let q = p.peek(); let n = *q; let y = arena[al](); let s = Two { a: x, b: y }; destroy s; n } }
struct WG: destruct { a: Arena } drop[p: Peek, al: Alloc] { let q = p.peek(); let n = *q; let y = arena[al](); let a = self.a; let s = Two { a: a, b: y }; destroy s; () }
fn mixed[p: Peek, al: Alloc](x: Arena) -> Int { let q = p.peek(); let n = *q; let y = arena[al](); let s = Two { a: x, b: y }; destroy s; n }
fn held[p: Peek, al: Alloc](x: Arena) -> Int { let q = p.peek(); let y = arena[al](); let s = Two { a: x, b: y }; destroy s; *q }
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a1 = arena[t](); with a1 { let b = rc[a1.alloc](5); destroy b };
        let a3 = arena[t](); with a3 { let b = rc[a3.alloc](5); destroy b };
        let w = WG { a: a3 };
        let n1 = mixed[p, al](a1);
        let n2 = with k = K[p, al] { k.u(arena[al]()) };
        destroy[p, al] w;
        let n3 = held[p, al](arena[al]());
        n1 +% n2 +% n3 -% 1
    } }
}
