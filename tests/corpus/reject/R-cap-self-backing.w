// corpus.md §5.A R-cap-self-backing ❌ R-NoReentry (`a` ∉ Δ_inst)


//~ ERROR R-NoReentry @7
//~ UNCHECKED ill-formed
handler ArenaOver[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main() -> Int { with a = ArenaOver[a] { 1 } }
//| with a = arena_over(a) { work() }
