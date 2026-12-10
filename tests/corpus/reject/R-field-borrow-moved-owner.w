// corpus.md §5.K.14 R-field-borrow-moved-owner ❌ R-Escape

// A borrow of a field of an inline struct dies when the struct's local is moved out, though the struct lives on in the new local (object-liveness monitor). (kills `src/interp.rs:1331:40: replace match guard f != DEREF && self.objs[*o].boxed with true in M<'a, 'p>::walk`, `src/interp.rs:1331:51: replace && with || in M<'a, 'p>::walk`)
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main() -> Int {
    let s = P { x: 1 };
    let r = &s.x;
    let t = s;
    *r
}
//| let s = P { x: 1 };
//| let r = &s.x;
//| let t = s;
//| *r
