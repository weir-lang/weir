// corpus.md §5.O.2 R-resume-value-field-borrow ❌ R-Escape

// A suspending clause's result is its `resume` value: `clause_precheck` records what the values of its own continuation's `resume`s, and of any `resume` of a continuation taken from handler state (in a clause or `finally`), borrow as its op's `OpResult`, so `op_deps` gives the perform result `x` as an origin (§8.10). Borrow-liveness monitor. A `once` clause's result is its `resume` value: `self.r` borrows `x`, so `q` holds a borrow of `x` past its block (R-Escape).
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
effect Rd { once op peek() -> &Int; }
handler H(r: &Int) for Rd { once peek() cont k { resume k(self.r) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    {
        let x = 5;
        with h = H(&x) { q = h.peek(); 0 };
        ()
    };
    *q
}
//| effect Rd { once op peek() -> &Int; }
//| handler H(r: &Int) for Rd { once peek() cont k { resume k(self.r) } }
//| fn main() -> Int {
//|     let y = 1;
//|     let q = &y;
//|     {
//|         let x = 5;
//|         with h = H(&x) { q = h.peek(); 0 };
//|         ()
//|     };
//|     *q
//| }
