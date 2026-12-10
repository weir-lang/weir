// corpus.md §5.K.5 R-borrow-moved-origin ❌ R-Escape

// `s` is moved while `b` borrows it (object-liveness monitor). `s` moves into `take` while `b` still borrows it.
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct S: forget { x: Int }
fn take(s: S) -> Unit { () }
fn main() -> Int {
    let s = S { x: 1 };
    let b = &s;
    take(s);
    b.x
}
//| let s = S { x: 1 }; let b = &s; take(s); b.x
