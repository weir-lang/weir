// corpus.md §5.K.208 R-bound-supply-of-a-reactor-past-a-limit ❌ R-BoundSupply: `f` runs within a limit that names `Net3` alone, and the executor supplied parks on a `Reactor` and owns slots
// Found by breaking the self-hosted check: with a mutant of `installed_holds` (extent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally { slot_drop(self.s) }
}
limit soft = names only { Net3} ;
fn f[ex: Net3]() -> Unit within soft { ex.nap(ex.waker(), 1) }
fn main[rx: Reactor, al: Alloc]() -> Unit { with ex = H[rx](slots[al]()) { f[ex]() } }
