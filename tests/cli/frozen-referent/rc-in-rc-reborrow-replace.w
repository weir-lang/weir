struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let s = &*(*(*b).c).r;
    let w = &b;
    replace((*(*w).c).r, 5);
    let x = *s;
    destroy b;
    x
}
