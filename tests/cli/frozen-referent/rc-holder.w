struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    *b.r = 5;
    let x = *(*w).r;
    destroy b;
    x
}
