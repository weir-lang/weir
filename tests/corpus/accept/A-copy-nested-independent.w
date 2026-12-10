// corpus.md §5.K.5 A-copy-nested-independent ✅ R-Kinds

// Copies of a bitcopy struct are independent, nested fields included.
//~ OUTCOME value 1
struct P: forget copy { x: Int }
struct Q: forget copy { p: P }
fn main() -> Int {
    let q = Q { p: P { x: 1 } };
    let a = q;
    a.p.x = 7;
    q.p.x
}
//| let q = Q { p: P { x: 1 } }; let a = q; a.p.x = 7; q.p.x
