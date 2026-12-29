// corpus.md §5.K.208 A-on-abort-loop-that-a-panic-leaves ✅ R-OnAbort: the argument of a `break` halts, and a guard on a literal holds a loop that is left by `break`, which no abort leaves (halt "m")
// Found by breaking the self-hosted check: with a mutant of `exits` (held.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME halt "m"
//~ TRACE fatal:m
fn main[p: Panic]() -> Int { let n: Int = loop { break  p.panic("m")  }; let c = 1 on_abort { let d = loop { break  };};}
