// corpus.md §5.K.33 R-with-generic-state-unportable-installer ❌ R-Par: an instance's state `Option<U>` is not portable when the installer's `U` is not, so `par` may not share `x` (R-ShareCap)
// A-with-generic-state-portable-installer's twin: the instantiated field types are judged in the installer's scope, both ways (`check_with`'s `fields_portable`).
//~ ERROR R-Par @9
effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler X<A: copy>(v: Option<A>) for T shared { tail tick() { () } }
handler C<U: copy>[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { with x = X<U>(None<U>) { par[th] i in 0..2 { x.tick() } } }
}
fn main[th: Threads]() -> Int { with c = C<Int>[th] { c.get() } }
