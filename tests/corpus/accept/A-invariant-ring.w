// corpus.md §5.W.11 A-invariant-ring ✅ R-Invariant: a write keeps the atoms that name it, with the others assumed of the old value
// `r.head = 0` keeps `head < cap` because the old `head < cap` gave `cap >= 1`; `len <= cap` names no written field.
//~ OUTCOME value 2
struct Ring: forget invariant head < cap, len <= cap { head: usize, len: usize, cap: usize }
fn advance(r: &mut Ring) -> Unit {
    let n = add_proved(r.head, 1usize);
    if n < r.cap { r.head = n; } else { r.head = 0usize; }
}
fn room(r: &Ring) -> usize { sub_proved(r.cap, r.len) }
fn main() -> usize {
    let r = Ring { head: 0usize, len: 2usize, cap: 4usize };
    advance(&mut r);
    advance(&mut r);
    room(&r)
}
