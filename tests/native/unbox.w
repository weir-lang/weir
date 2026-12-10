// `unbox[c](b)` natively (docs/research/unbox.md): the payload is loaded out of the box and the
// block freed through the `Free` serving its region, the payload's glue not run; a payload of
// one word, of five, a box's box, a block freed by a user clause (trace), an arena's box (freed
// with the arena) and a list taken apart node by node. Nothing is left on the heap.
struct S: destruct { x: Int } drop { event("drop") }
struct Big: forget { a: Int, b: Int, c: Int, d: Int, e: Int }
struct Node: destruct { v: Int, next: Option<Box[home] Node> }
handler Logged[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn sum[fr: Free](l: Option<Box[_] Node>) -> Int {
    let acc = 0;
    let cur = l;
    loop {
        match cur {
            Some(b) => {
                let n = unbox[fr](b);
                match n { Node(v, next) => { acc = acc +% v; cur = next; } }
            },
            None => { break; },
        }
    };
    acc
}
fn main[al: Alloc, fr: Free]() -> Int {
    let i = unbox(new[al] (40));
    let big = unbox[fr](new[al] Big { a: 1, b: 2, c: 3, d: 4, e: 5 });
    let s = unbox(unbox(new[al] (new[al] S { x: 3 })));
    let sx = s.x;
    destroy s;
    let logged = with a = Logged[al] {
        let t = unbox[a](new[a] S { x: 4 });
        let v = t.x;
        destroy t;
        v
    };
    let ar = arena[al]();
    let p = with ar { unbox(new[ar.alloc] Big { a: 6, b: 7, c: 8, d: 9, e: 10 }) };
    destroy ar;
    let n3 = new[al] Node { v: 1, next: None<Box[_] Node>() };
    let n2 = new[al] Node { v: 2, next: Some<Box[_] Node>(n3) };
    let n1 = new[al] Node { v: 3, next: Some<Box[_] Node>(n2) };
    let total = sum[fr](Some<Box[_] Node>(n1));
    i +% big.e +% sx +% logged +% p.e +% total
}
