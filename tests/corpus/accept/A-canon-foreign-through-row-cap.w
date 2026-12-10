// corpus.md §5.W.17 A-canon-foreign-through-row-cap ✅ R-Canon: a canonical clause reaches an extern with no declared row through its row capability (decision 667)
// The clause performs `Out`, a capability the installation supplies: the `Ffi` handler's clause row carries `foreign` (R-NoAmbient clause 1), which the installer sees (R-BoundSupply clause 2), so the canonical clause's own residual is the trait row's (R-Canon clause 7). Trace `in C`.
//~ OUTCOME value ()
//~ TRACE in C
extern "C" fn put_c(n: Int) -> Unit {
    event("in C");
    ()
}

effect Out {
    tail op put(n: Int) -> Unit;
}

effect Show<Self_> {
    tail op show(__self: &Self_) -> Unit row { Out };
}

struct K: forget copy {
    k: Int,
}

handler Show__K[o: Out] for Show<K> {
    tail show(__self: &K) { o.put(__self.k) }
}

canon Show<K> = Show__K;

handler Ffi for Out {
    tail put(n: Int) { put_c(n) }
}

fn main() -> Unit {
    let x = K { k: 1 };
    with o = Ffi { with h = canon Show<K>[o] { h.show(&x) } }
}
