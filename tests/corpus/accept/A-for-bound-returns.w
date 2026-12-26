// corpus.md §5.U A-for-bound-returns ✅ W-For: a counted `for` whose lower or upper bound leaves the function takes its variable's type from the other bound
//~ OUTCOME value 7
fn low() -> Int { for i in (return 3)..4u8 { let k: u8 = i; }; 5 }
fn high() -> Int { for i in 4u8..(return 4) { let k: u8 = i; }; 5 }
fn main() -> Int { low() +% high() }
