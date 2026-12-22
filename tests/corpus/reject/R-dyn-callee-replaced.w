// corpus.md §5.G R-dyn-callee-replaced ❌ R-Loan: R-Dyn clause 10, an argument of a call of a boxed closure replaces and destroys the box the call found: it was accepted, and the body ran on a freed block
//~ ERROR R-Loan @6
//~ UNCHECKED violation object-liveness
fn main[al: Alloc, f: Free]() -> Int {
    let g = dyn[al] |x: Int| -> Int { x +% 10 };
    let v = g({ let o = replace(&mut g, dyn[al] |x: Int| -> Int { x +% 20 }); destroy o; 1 });
    destroy g;
    v
}
