// corpus.md §5.J R-envelope-inner-box ❌ R-Envelope, R-FrameAlloc: a boxed closure hands a `once` op of its capability parameter a callback suspending on a handler the closure installs (decision 16150)
// A call supplies the parameter from outside the box's body, so every `with` of the body is inside it (clause 14). Nothing sees which of its suspensions are cleanup, so all are (R-FrameAlloc clause 8).
//~ ERROR R-FrameAlloc @11
//~ ERROR R-Envelope @13
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
fn main[al: Alloc portable, fr: Free]() -> Int { with a = HO {
    let g = dyn[al] fn[m: Alloc portable, c: O shared] || -> Int { with b = HI {
        c.o(|| -> Int { b.i() })
    } };
    let v = g[al, a]() on_abort { destroy[fr] g };
    destroy[fr] g;
    v
} }
