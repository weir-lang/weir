struct S2: forget { r: &mut Int }
struct S3: forget { c: Ref[home] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let b = alloc_ref(a, S3 { c: q });
    let s = &*(*b).c.r;
    let w = &b;
    *(*w).c.r = 5;
    *s
}
