// corpus.md §5.J R-pause-mutual-recursion-waits ❌ R-Residual: one of two functions that call each other pauses, so a call of the other does
// `pauses` grows round by round from nothing: `odd`'s fact reaches `even`'s, then the limited caller.
//~ ERROR R-Residual @13
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn even[y: Y, al: Alloc](n: Int) -> Int { if n < 1 { y.read() } else { odd[y, al](n -% 1) } }
fn odd[y: Y, al: Alloc](n: Int) -> Int { if n < 2 { y.rest() } else { () }; even[y, al](n -% 1) }
fn f[y: Y, al: Alloc]() -> Int within edges {A} { even[y, al](4) }
fn main[al: Alloc]() -> Int { with y = H { f[y, al]() } }
