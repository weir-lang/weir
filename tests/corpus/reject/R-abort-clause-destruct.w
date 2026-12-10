// corpus.md §5.L.3 R-abort-clause-destruct ❌ W-ExplicitDrop

// On the `coin()` path the clause aborts with destruct `g` owned (explicit-drop monitor). On the `coin()` path the clause aborts with destruct `g` still owned, so its destructor never runs.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct { v: Int } drop { event("drop") }
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { let g = G { v: 1 }; if coin() { abort(5) } else { () }; destroy g; 1 } }
fn main() -> Int { with e = F { e.op() } }
//| fallible op() { let g = G { v: 1 }; if coin() { abort(5) } else { () }; destroy g; 1 }
