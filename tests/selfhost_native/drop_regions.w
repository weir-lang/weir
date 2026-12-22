// Each value goes back through the `free` that serves its own region: the heap's, none for an
// arena's, whose storage goes with it, and a user allocator's clause for what it gave out.
//~ OUTCOME value 1043
struct List: destruct { head: Int, tail: Option<Box[home] List> }
struct Cell: destruct { n: Int }
struct Bag<T>: destruct { data: Ptr[home] T, len: usize } drop[f: Free[home]] {
    unsafe {
        for i in 0usize..self.len { destroy_raw(ptr_offset(self.data, i)) };
        free_raw[f](self.data, self.len)
    }
}
handler Counted[up: Alloc](mut n: &mut Int) for Alloc region up {
    fallible alloc(l: Layout) { *self.n = *self.n +% 1; up.alloc(l) }
    tail free(m: Mem[_]) { *self.n = *self.n +% 100; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn list[a: Alloc](n: Int) -> Option<Box[_] List> {
    if n == 0 { None<Box[_] List>() } else {
        let tail = list[a](n -% 1);
        Some<Box[_] List>(new[a] List { head: n, tail: tail })
    }
}
fn sum(l: &Option<Box[_] List>) -> Int {
    match &*l { Some(b) => b.head +% sum(&b.tail), None => 0 }
}
fn bag<r: region>[a: Alloc[r]]() -> Bag<Box[r] Cell>[r] {
    let p: Ptr[r] Box[r] Cell = alloc_raw<Box[r] Cell>[a](2usize);
    unsafe {
        ptr_write(p, new[a] Cell { n: 3 });
        ptr_write(ptr_offset(p, 1usize), new[a] Cell { n: 4 });
        Bag<Box[r] Cell> { data: p, len: 2usize }
    }
}
fn main[al: Alloc]() -> Int {
    let kept = list[al](4);
    let b = bag[al]();
    destroy b;
    let a = arena[al]();
    let s = with a {
        let l = list[a.alloc](5);
        let b = bag[a.alloc]();
        destroy b;
        let s = sum(&l);
        destroy l;
        s
    };
    destroy a;
    let n = 0;
    with c = Counted[al](&mut n) {
        let x = new[c] Cell { n: 7 };
        let y = unbox[c](x);
        let z = new[c] Cell { n: y.n };
        destroy z
    };
    let t = sum(&kept);
    destroy kept;
    s +% t +% n *% 5 +% 8
}
