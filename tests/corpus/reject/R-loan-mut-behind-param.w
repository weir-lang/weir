// corpus.md §5.L.4 R-loan-mut-behind-param ❌ R-Loan: A-loan-shared-behind-param's neighbour: what is stored behind the other parameter is an `&mut`, which a write through that parameter goes through
//~ ERROR R-Loan @10
//~ UNCHECKED violation noalias
struct M: forget { m: &mut Int }
fn put(src: &mut Int, o: &mut M) -> Unit { (*o).m = src; }
fn both(x: &mut Int, o: &mut M) -> Unit { *x = 1; *(*o).m = 2; }

fn twice(src: &mut Int, o: &mut M) -> Unit {
    put(src, o);
    both(src, o)
}

fn main() -> Int {
    let x = 0;
    let y = 0;
    let o = M { m: &mut y };
    twice(&mut x, &mut o);
    0
}
