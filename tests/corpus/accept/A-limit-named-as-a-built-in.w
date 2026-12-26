// corpus.md §5.K.207 A-limit-named-as-a-built-in ✅ W-Name: a limit is named as a built-in and names an effect whose op takes a callback within that limit: limits have names of their own, and only one limit's of another go in a circle
//~ OUTCOME value 1
limit pool = names only {Ru} ground {heap, block, halt};
effect Ru { tail op run(f: fn() -> Unit within pool) -> Unit; }
handler RuH for Ru { tail run(f: fn() -> Unit) { f() } }
fn main() -> Int within pool { with ru = RuH { ru.run(|| -> Unit { () }) }; 1 }
