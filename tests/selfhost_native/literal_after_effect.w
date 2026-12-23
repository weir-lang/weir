// A left operand that ends in a bare literal runs first all the same.
fn main() -> Int { let x = 5; { x = 9; 1 } +% x }
