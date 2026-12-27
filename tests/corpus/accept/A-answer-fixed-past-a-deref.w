// corpus.md §5.K.17 A-answer-fixed-past-a-deref ✅ value 6: the second clause fixes the answer type, so the first may dereference what it is given, though no clause before it says that is a borrow (decision 16732)
//~ OUTCOME value 6
effect P { once op a() -> Unit; once op b() -> Unit; }
handler Hold[al: Alloc](v: &Int, w: &Int) for P {
    once a() cont k { let r = resume k(()); if *r == 5 { self.w } else { r } }
    once b() cont k { let r = resume k(()); self.v }
}
fn main[al: Alloc]() -> Int {
    let x = 5;
    let y = 6;
    let r = with h = Hold[al](&x, &y) { h.a(); h.b(); &x };
    *r
}
