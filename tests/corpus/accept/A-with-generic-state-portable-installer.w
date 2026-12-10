// corpus.md §5.K.33 A-with-generic-state-portable-installer ✅ R-ShareCap: an instance's state `Option<U>` is portable when the installer's `U: portable` is, whatever the handler's own parameter `A` declares, so `par` shares `x` (value 0)
// (bug: `check_with` judged the instantiated field types' portability under the handler's type parameters, though they name the installer's, so `X<U>` had a non-portable token unless `X` spelled its parameter `U`) R-with-generic-state-unportable-installer is the twin.
//~ OUTCOME value 0
effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler X<A: copy>(v: Option<A>) for T shared { tail tick() { () } }
handler C<U: copy portable>[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { with x = X<U>(None<U>) { par[th] i in 0..2 { x.tick() } } }
}
fn main[th: Threads]() -> Int { with c = C<Int>[th] { c.get() } }
