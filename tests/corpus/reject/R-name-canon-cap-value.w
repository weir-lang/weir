// corpus.md §5.K.34 R-name-canon-cap-value ❌ W-Name: `with h = canon …` binds the capability `h` in a function with a value `h`
// A name binds in one namespace per code unit (W-Name), a canonical installation's capability included. (kills `src/check/walk.rs:327:13: delete match arm ExprKind::WithCanon{cap, ..} in binders_in_block`)
//~ ERROR W-Name @9
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
fn main() -> Bool {
    let h = 1;
    with h = canon Eq<Int> { let i = 2; h.eq(&i, &i) }
}
