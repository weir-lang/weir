// corpus.md §5.W.27 A-export-cpu ✅ R-ExportRoot clause 1: an export may ask the root's `Cpu` which features there are, as a `memcpy` does before its wide loop
// Both arms answer alike, whichever the CPU has, so the interpreter, whose `Cpu` answers every feature, and a binary agree.
//~ OUTCOME value 42
export "C" fn wide[cpu: Cpu](n: Int) -> Int { if cpu.avx2() { n +% n } else { n *% 2 } }
fn main[cpu: Cpu]() -> Int { wide[cpu](21) }
