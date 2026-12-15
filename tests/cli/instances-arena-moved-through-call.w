// An arena moved through a call keeps its region: `rda` borrowing it before and after the move is one instance.
fn rda(o: &Arena[_]) -> Int { 1 }
fn pass<r: region>(a: Arena[r]) -> Arena[r] { a }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = rda(&a);
    let a2 = pass(a);
    let m = rda(&a2);
    destroy a2;
    n +% m
}
