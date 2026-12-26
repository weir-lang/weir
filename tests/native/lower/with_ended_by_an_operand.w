// Replaces tests/native.rs `WITH_ENDED_BY_AN_OPERAND`.
effect Q { tail op q() -> Int; }
handler Plain for Q { tail q() { 1 } }
fn id(x: Int) -> Int { x }
fn seven() -> Int { 7 }
fn main() -> Int { let v: Int = with g = Plain { id(return seven()) }; v +% 1 }

//> outcome: value 7
//> trace:
