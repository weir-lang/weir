// corpus.md §5.K.17 R-envelope-callback-handed-on-past-a-clause-that-holds ❌ R-Envelope: a callback is run, or handed to a function, in the body of a `with` whose clause holds a value over its `resume`: it may not abort (decision 16992)
//~ ERROR R-Envelope @15
//~ ERROR R-Envelope @16
//~ ERROR R-Envelope @17
//~ ERROR R-Envelope @18
//~ UNCHECKED outcome
effect P { once op p() -> Unit; }
handler Hold[al: Alloc, fr: Free] for P shared { once p() cont k { let r = rc[al](1); resume k(()); destroy r; () } }
handler Nop[al: Alloc] for P shared { once p() cont k { resume k(()); () } }
fn inner(f: fn() -> Unit) -> Unit { f() }
fn c1[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); inner(g) } }
fn c2[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); g() } }
fn c3[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); let q = || -> Unit { g() }; q() } }
fn c4[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); inner(|| -> Unit { g() }) } }
fn t1[al: Alloc, fr: Free]() -> Unit { with io = LocalExecutor { c1[al, fr](|| -> Unit { io.readable() }) } }
fn t2[al: Alloc, fr: Free]() -> Unit { with io = LocalExecutor { c2[al, fr](|| -> Unit { io.readable() }) } }
fn t3[al: Alloc, fr: Free]() -> Unit { with io = LocalExecutor { c3[al, fr](|| -> Unit { io.readable() }) } }
fn t4[al: Alloc, fr: Free]() -> Unit { with io = LocalExecutor { c4[al, fr](|| -> Unit { io.readable() }) } }
fn main() -> Int { 0 }
