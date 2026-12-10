fn main[al: Alloc, fr: Free]() -> Int {
    let d = dyn[al] || -> Int { 3 };
    let r = &d;
    let old = replace(&mut d, dyn[al] || -> Int { 9 });
    destroy[fr] old;
    let n = r();
    destroy[fr] d;
    n
}
