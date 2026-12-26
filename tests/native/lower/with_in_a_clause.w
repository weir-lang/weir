// Replaces tests/native.rs `WITH_IN_A_CLAUSE`.
effect P { once op a() -> Unit; }
effect Q { tail op q() -> Int; }
handler Plain for Q { tail q() { 1 } }
handler Outer[al: Alloc] for P { once a() cont k { with g = Plain { resume k(()) } } }
fn main[al: Alloc]() -> Int { with h = Outer[al] { h.a(); 5 } }

//> outcome: value 5
//> trace:
