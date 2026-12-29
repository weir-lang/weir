// corpus.md §5.K.208 A-footprint-replace-of-a-param-in-a-loop ✅ a loop leaves by `break` with what a `replace` of a parameter's own local gave, and the entry says what the body writes (value 0)
// Found by breaking the self-hosted check: without what `Broken.part` (footprint.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 0
struct P: forget copy { a: Int, b: Int }
struct R: forget copy { n: Int }
handler Catch for Throw { raise throw(m: Str) { 0} }
fn f0( x2: &mut R, x3: &mut Int) -> Int { let x4 = loop { break  replace(&mut x3, &mut (*x2).n)  }; if coin() { let x8 = |x9: P, x10: &Int| -> &Int { *x4 = bit_xor(*x4, 0); let x11 = &*x10; x11 };} else {}; 0}
fn main[al: Alloc]() -> Int { if true { let x13 = loop { break  with c14 = Catch { let x15 = new[al] P {a: 3,b: 7}; destroy x15; 0}  };} else {}; 0}
