// corpus.md §5.K.26 R-generic-expansive-recursion ❌ W-Type: `grow<T>` calls itself at `Option<T>`, a larger argument on a cycle of the instantiation graph, so monomorphisation never ends (W-Type, the expansive use)
//~ ERROR W-Type @4
fn grow<T: copy>(n: Int, x: T) -> Int {
    if n == 0 { 0 } else { grow<Option<T>>(n -% 1, Some<T>(x)) }
}
fn main() -> Int { grow<Int>(3, 1) }
