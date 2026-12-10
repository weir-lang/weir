// corpus.md §5.K.17 R-answer-discard ❌ R-Linear

// `discard r` of a linear `R`: the body's value may own a box (here `struct L: linear { b: Box[home] V }`), which `discard` would abandon. Unchecked, explicit-drop monitor. `discard` of the `with`'s value in a clause: a linear answer may own a box, which `discard` would abandon (R-Linear in the clause).
//~ ERROR R-Linear @9
//~ UNCHECKED violation explicit-drop
struct V: forget { v: Int }
struct L: linear { b: Box[home] V }
effect P { once op a() -> Unit; }
handler Drop[f: Fatal, fal: Alloc] for P { once a() cont k { let r = resume k(()); discard r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let l = with h = Drop[f, al] { h.a(); L { b: new[al] V { v: 1 } } }; f.fatal("after") }
