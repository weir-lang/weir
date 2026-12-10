// corpus.md §5.T A-enum-arena-list ✅ Linked list in an arena region using a homed `Opt` enum with `Ref[home] Node`
//~ OUTCOME value 60
enum Link: forget copy { Next(Ref[home] Node), Nil }
struct Node: forget copy { val: Int, next: Link }
fn sum(n: Ref[_] Node) -> Int {
    let rest = match n.next {
        Next(next) => sum(next),
        Nil => 0,
    };
    n.val +% rest
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n3 = alloc_ref(a, Node { val: 30, next: Nil });
    let n2 = alloc_ref(a, Node { val: 20, next: Next(n3) });
    let n1 = alloc_ref(a, Node { val: 10, next: Next(n2) });
    sum(n1)
}
