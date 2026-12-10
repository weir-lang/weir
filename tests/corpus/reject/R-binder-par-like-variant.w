// corpus.md §5.K.22 R-binder-par-like-variant ❌ W-Name As R-binder-closure-param-like-variant with a `par` branch index (decision 271; ill-formed run)
//~ ERROR W-Name @9
//~ UNCHECKED ill-formed
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op ping() -> Unit; }
handler P[w: Threads, al: Alloc] for E shared cross {
    tail ping() { () }
    finally {
        par[w] Empty in 0..2 {
            let p = arena[al]();
            let r = alloc_ref(p, Empty);
            match *r { Full(v) => (), Empty => () }
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Unit { with h = P[th, al] { h.ping() } }
