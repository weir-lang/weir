// corpus.md §5.D.1 A-identity-raise-clause-value ✅ `raise op get(b: T) -> Box[heap] P` answered by a `raise` clause whose value, the arena box it is handed, is its `with`'s and never the op's result
// Decision 12877 (a mutant of the review's diff survived without it). A clause's value is walked at the op's result type only where it is that result, a `tail` or `fallible` clause's; a `raise` clause's value is the `with`'s, typed `Box[a] P`, so `region-identity` stays silent (value 2).
//~ OUTCOME value 2
struct P: forget { x: Int }
effect Get<T> { raise op get(b: T) -> Box[heap] P; }
handler H<T: forget owned> for Get<T> { raise get(b: T) { b } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a {
        let b = with h = H<Box[a] P> { let c = h.get(new[a.alloc] P { x: 2 }); forget c; new[a.alloc] P { x: 1 } };
        let n = b.x;
        forget b;
        n
    };
    destroy a;
    n
}
