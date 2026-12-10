// corpus.md §5.U R-break-across-closure ❌ W-Exit
//~ ERROR W-Exit @8

// `break` inside a closure cannot target a `loop` outside the closure (W-Exit).
fn call(g: fn() -> Int) -> Int { g() }
fn main() -> Int {
    loop {
        let x = call(|| -> Int { break 1 });
        break x
    }
}
