// corpus.md §5.K.208 R-conform-a-linear-clause-of-a-once-op-that-cancels ❌ R-Conform: `a` is a `once` op and its clause is `linear`, which may not cancel; the clause is told of that and not of the type that the cancelled answer would have
// Found by breaking the self-hosted check: with a mutant of `cancelled` (cancelled.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @8
//~ UNCHECKED violation explicit-drop
effect E { once op a() -> Unit; linear op b() -> Unit; }
struct B: destruct { n: Int } drop[e: E] { e.b() }
handler H[al: Alloc](mut q: Queue[Unit, linear]) for E {
    linear a() cont k { cancel k; let j = pop(self.q); let z: Box[_] Int = resume j(()); z }
    linear b() cont k { push(self.q, k); new[al] (6) }
    finally { drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    let r = with h = H[al](queue()) { let b = B { n: 1 }; h.a() on_abort { destroy b }; destroy b; new[al] (9) };
    destroy r;
    0
}
