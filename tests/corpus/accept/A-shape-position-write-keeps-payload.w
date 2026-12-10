// corpus.md §5.T A-shape-position-write-keeps-payload ✅ R-ShapeStable clause 11: a write of a struct's `Option` position keeps a local, and a call operand already evaluated, borrowing into the payload of its sibling `Option<Node>` field
// `s.at = …` writes an `Option<usize>` place: neither `r: &Int` nor the pending operand `&c.val` can borrow into its shapes, so the write keeps their dependence on the variant node of `s`, by their own type (decision 9980; kills the deletion of `retire_variants_by`'s variable/pending arm, decision 9982).
//~ OUTCOME value 11
struct Node: forget { val: Int, next: Option<usize> }
struct S: forget { cur: Option<Node>, at: Option<usize> }
fn plus(x: &Int, y: Int) -> Int { *x +% y }
fn main() -> Int {
    let s = S { cur: Some<Node>(Node { val: 5, next: None<usize>() }), at: Some<usize>(0usize) };
    let a = match &s.cur {
        Some(c) => {
            let r = &c.val;
            s.at = None<usize>();
            *r
        },
        None => 0,
    };
    let b = match &s.cur {
        Some(c) => plus(&c.val, { s.at = Some<usize>(1usize); 1 }),
        None => 0,
    };
    a +% b
}
