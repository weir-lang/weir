// corpus.md §5.D.1 A-never-operand-arm ✅ W-Type: a built-in one of whose operands never returns is of every type, so as an arm it leaves the type to the others
//~ OUTCOME value 10
fn first[p: Panic](x: Int) -> Int { if x < 1 { add[p](p.panic("a"), 3) } else { x } }
fn second[p: Panic](x: u8) -> u8 { if x < 1u8 { shl[p](3u8, p.panic("b")) } else { x } }
fn both[p: Panic](o: Option<Int>) -> Int { match o { Some(n) => n, None => checked_or[p](p.panic("c")) } }
fn checked_or[p: Panic](x: Int) -> Int { if x < 1 { mul[p](p.panic("d"), p.panic("e")) } else { x } }
fn main[p: Panic]() -> Int { first[p](2) +% from<u8, Int>(second[p](3u8)) +% both[p](Some<Int>(4)) +% checked_or[p](1) }
