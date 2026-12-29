// corpus.md §5.K.208 R-envelope-callback-within-a-limit-with-no-edge ❌ R-Envelope: `h` runs its callback within a limit that allows no edge, and is handed one that throws
// Found by breaking the self-hosted check: with a mutant of `performs` (row.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Envelope @12
//~ UNCHECKED violation effect-row
limit q = names any edges {} ;
limit soft = names only {} ;
handler Catch for Throw { raise throw(m: Str) { 0 } }
effect Go { tail op go(f: fn() -> Int) -> Int; }
handler H for Go shared { tail go(f: fn() -> Int) { f() } }
fn j(f: fn() -> Int) -> Int { with g = H { g.go(f) } }
fn h(f: fn() -> Int) -> Int { within q { j(f) } }
fn main() -> Int { with t = Catch { h(|| -> Int { t.throw("m"); 1 }) } }
