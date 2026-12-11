// corpus.md §5.W.22 R-cpu-isa-handler ❌ W-Root: a program's own handler of `Isa`, and of an effect including it
//~ ERROR W-Root @6
//~ ERROR W-Root @7
// An `Isa` capability names the instruction set its holder is compiled for, and native code reads the level from the prelude's handler that supplied it, `Widest` or a feature's: a program's own handler would name no level, and its `level` clause could answer one the code does not run at (W-Root clause 9; systems.md §18.4 "Dispatch without a `Cpu`", decision 14070).
effect Tuned : Isa { tail op go() -> Int; }
handler Plain for Isa { tail level() { X86V4 } }
handler AlsoPlain for Tuned { tail level() { X86V3 } tail go() { 1 } }
fn kernel[i: Isa](x: Int) -> Int { x }
fn main() -> Int { with i = Plain() { kernel[i](1) } }
