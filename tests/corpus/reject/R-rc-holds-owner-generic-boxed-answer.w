// corpus.md §5.K.53 R-rc-holds-owner-generic-boxed-answer ❌ R-RegionRef: `rc` in a heap of a `destruct` type parameter, a struct holding a tracked owner, a box of one, and a `destruct` answer type
// A cell in a heap may sit in a never-destroyed cycle, so its payload must not hold a tracked or pool owner (R-RegionRef clause 10): `T: destruct`, `H` with a `Tracked` field, `Box[heap] H`, and the clause's `r: R` whose answer bound `destroy r` lowered to `destruct` all may. (kills in `Index<'p>::owns_owner_in`: `replace … -> bool with false` (also `owns_owner`'s), and the deleted arms `Ty::Param(n)`, `Ty::Answer(k)`, `Ty::Owner(Tracked | Pool, _)`, `Ty::Boxed | Rc | Mutex`, `Ty::Named(..)`, and `1044:76`/`1045:38: replace != with ==`)
//~ ERROR R-RegionRef @8
//~ ERROR R-RegionRef @11
//~ ERROR R-RegionRef @14
//~ ERROR R-RegionRef @20
struct H: destruct { t: Tracked[Int] }
fn gen<T: destruct>[al: Alloc](x: T) -> Unit { let r = rc[al](x); destroy r }
fn main[al: Alloc]() -> Int {
    let h = H { t: tracked_arena[al]() };
    let r = rc[al](h);
    destroy r;
    let b = new[al] H { t: tracked_arena[al]() };
    let q = rc[al](b);
    destroy q;
    0
}
struct D: destruct {} drop { event("drop") }
effect P { once op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); if coin() { destroy r } else { let c = rc[al](r); destroy c }; f.fatal("done") } }
fn other[f: Fatal, al: Alloc]() -> Unit { let d = with h = Done[f, al] { h.a(); D {} }; destroy d }
