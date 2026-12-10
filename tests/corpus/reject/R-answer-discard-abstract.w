// corpus.md §5.K.22 R-answer-discard-abstract ❌ R-Linear
// `y` destroys its body result `r: R`, so inference narrows `H`'s answer bound to a type that is not linear (R-Bound); `z` discards its `r`. Under that bound `R` may still own continuations (a destruct struct holding a `Queue` its glue drains), which `discard` would abandon: R-Linear (decision 285). `discard` of an abstract answer is always R-Linear, so the R-Forget the recheck at the `with` reported for `L`'s skipped destructor, the same `discard` at `R = L`, is not reported since decision 334.
//~ ERROR R-Linear @8
struct L: destruct { n: Int } drop { event("drop") }
effect Y { once op y() -> Unit; once op z() -> Unit; }
handler H[al: Alloc] for Y {
    once y() cont k { let r = resume k(()); destroy r; loop {} }
    once z() cont k { let r = resume k(()); discard r; loop {} }
}
fn main[al: Alloc]() -> Int { let l = with c = H[al] { c.y(); L { n: 1 } }; let n = l.n; destroy l; n }
