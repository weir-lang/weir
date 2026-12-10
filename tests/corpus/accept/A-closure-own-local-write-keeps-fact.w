// corpus.md §5.K.147 A-closure-own-local-write-keeps-fact ✅ R-OverflowFact: a closure that assigns its own `x`, or a field of its own `s`, spelled like the outer one a fact names, writes nothing outside it: the fact `x < 10u8` (`s.b < 10u8`) outlives making and calling it and discharges `add_proved` (decision 7800; value 7)

// Making a closure forgets the facts on the storage outside it that its body assigns or borrows `&mut` (`check::free_writes_of`, `unsettle_writes`): a place rooted, through fields and dereferences (`place_root`), at a binder of the body is the body's own. Each of the five mutants of `place_root` the landing pass of decision 7746 left unkilled (mutants.land/883364ec-7fe277dc.txt) took such a place for the outer one and forgot its fact (R-OverflowFact at each `add_proved`; deleting the field arm, at `own_field`'s only). R-fact-closure-body-writes-field is the closure that writes the outer field.
//~ OUTCOME value 7
struct S: forget copy { a: u8, b: u8 }
fn own_var(x: u8) -> u8 {
    if x < 10u8 {
        let f = || -> u8 { let x = 0u8; x = 255u8; x };
        let y = f();
        add_proved(x, 1u8)
    } else {
        0u8
    }
}
fn own_field(s: S) -> u8 {
    if s.b < 10u8 {
        let f = || -> u8 { let s = S { a: 0u8, b: 0u8 }; s.b = 255u8; s.b };
        let y = f();
        add_proved(s.b, 1u8)
    } else {
        0u8
    }
}
fn main() -> u8 { own_var(3u8) +% own_field(S { a: 1u8, b: 2u8 }) }
