// corpus.md §5.W.18 R-dyn-captures-cap ❌ R-Dyn

// The literal uses capability `p` of the `with` it is written in; called after the `with`, `p`'s instance is gone (R-Dyn clause 2). The ambient monitor catches the perform on an inactive handler.
//~ UNCHECKED violation ambient
//~ ERROR R-Dyn @9
effect Log { tail op log(x: Int) -> Unit; }
handler Print for Log { tail log(x: Int) { event("log") } }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = with p = Print { dyn[al] |x: Int| -> Int { p.log(x); x } };
    let r = f(1);
    destroy f;
    r
}
