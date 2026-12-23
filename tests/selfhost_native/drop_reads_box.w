// Reading through a box field in a `drop` block moves nothing: the box's glue still runs.
struct L: destruct { n: Str } drop { event(self.n) }
struct S: destruct { b: Box[home] L } drop { event((*self.b).n) }
fn main[al: Alloc]() -> Int { let s = S { b: new[al] L { n: "b" } }; destroy s; 1 }
