// corpus.md §5.K.45 R-op-origin-self-path ❌ W-Type, W-Name: an op's declared result origin `self` names the handler instance whole, never a path under it; any other root must be a parameter
// `-> &{self.n} Int` and `-> &{self[0]} Int` are W-Type; `-> &{zz} Int` names no parameter of `c` (decision 647). Static only.
//~ ERROR W-Type @7
//~ ERROR W-Type @8
//~ ERROR W-Name @9
effect E {
    tail op a() -> &{self.n} Int;
    tail op b() -> &{self[0]} Int;
    tail op c(x: &Int) -> &{zz} Int;
}
fn main() -> Int { 0 }
