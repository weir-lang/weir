// corpus.md §5.K.14 R-kernel-field-glue-self-after-move ❌ W-Move, R-Escape
// A-kernel-field-glue-self-borrow-before-move with the move first: `&self` whole after `let s = self.s` names a moved field (W-Move, `place_walk`), and the borrow depends on every field's node (`self_origins`), so reading through it is R-Escape. Inside Kernel W since S6 R3 (decision 2260): `KW.check`'s `selfFieldsHere` and `placeOrigins` of `self` whole. No monitor: the run's glue reads only `d`, which is still there.
//~ ERROR W-Move @10
//~ ERROR R-Escape @11
// --- shared setup ---
struct S: linear {}
struct P: destruct { s: S, d: Int } drop {
    let s = self.s;
    discard s;
    let r = &self;
    let n = (*r).d;
    event("p")
}
fn main() -> Int {
    let p = P { s: S {}, d: 2 };
    destroy p;
    0
}
