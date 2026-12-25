// corpus.md §5.D.1 A-handler-gen-state ✅ a handler's clauses and `finally` read, make and write nodes through `Gen` handles in its state, of pools installed around it: by its region parameters, by `_`, inside a struct and an enum, behind a `&Pool`, performed on by the installer, by a function and by a `dyn` box over another pool's region
// A clause has its frame alone, so natively the frame holds the address of each pool a handle in the state may name (decision 16441); before it, `weir build` refused every such program ("unknown pool region").
//~ OUTCOME value 5031
struct N: forget copy { v: Int }
struct At: forget copy { n: Gen[home] N }
effect Ask { tail op ask() -> Int; }
handler One<r: region>[pn: Panic](h: Gen[r] N) for Ask { tail ask() { gen_get[pn](self.h).v } }
handler Two<r: region, s: region>[pn: Panic](a: At[r], o: Option<Gen[s] N>) for Ask {
    tail ask() {
        let k = self.a;
        let v = gen_get[pn](k.n).v;
        match self.o { Some(g) => v +% gen_get[pn](g).v, None => v }
    }
}
handler Count[pn: Panic](p: &Pool[_; N], mut h: Gen[_] N) for Ask {
    tail ask() {
        let v = gen_get[pn](self.h).v;
        self.h = gen_new(*self.p, N { v: v +% 1 });
        v
    }
}
handler Last[pn: Panic](h: Gen[_] N) for Ask {
    tail ask() { 2 }
    finally { gen_set[pn](self.h, N { v: 9 }); }
}
fn twice[a: Ask]() -> Int { a.ask() +% a.ask() }
fn call<r: region>[pn: Panic](b: &Box[heap] dyn fn[a: Ask, pk: Panic](Gen[r] N) -> Int, g: Gen[r] N, q: &Pool[_; N]) -> Int {
    let k = gen_new(*q, N { v: 500 });
    with a = One[pn](k) { b[a, pn](g) }
}
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let g = gen_new(p, N { v: 3 });
    let k = gen_new(q, N { v: 1000 });
    let b = dyn[al] fn[a: Ask, pk: Panic] |h: Gen[p] N| -> Int { gen_get[pk](h).v +% a.ask() };
    let x = call[pn](&b, g, &q);
    let y = with a = One[pn](k) { twice[a]() };
    let z = with a = Two[pn](At { n: k }, Some<Gen[p] N>(g)) { a.ask() };
    let w = with a = Count[pn](&q, k) { twice[a]() };
    let l = with a = Last[pn](g) { a.ask() };
    destroy b;
    let v = gen_get[pn](g).v;
    destroy p; destroy q;
    x +% y +% z +% w -% 487 +% l +% v
}
