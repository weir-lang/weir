// The place assigned to is found after the value, which replaces the box it is reached through.
struct S: forget copy { a: Int }
fn main[al: Alloc]() -> Int {
  let x = new[al] S { a: 1 };
  x.a = { let y = replace(&mut x, new[al] S { a: 5 }); destroy y; 9 };
  let r = x.a; destroy x; r
}
