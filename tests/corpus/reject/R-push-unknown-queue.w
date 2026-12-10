// corpus.md §5.K.14 R-push-unknown-queue ❌ R-ContCapture, W-Name, W-Type

// `push` into an unknown queue reports the name once, and still checks that the pushed value is a continuation. (kills `src/check/builtins.rs:80:29: replace match guard !matches!(vt, Ty::Cont(..) | Ty::Error | Ty::Never) with true in Checker<'p>::check_builtin`; `src/check/builtins.rs:80:29: replace match guard !matches!(vt, Ty::Cont(..) | Ty::Error | Ty::Never) with false in Checker<'p>::check_builtin`; `src/check/builtins.rs:80:29: delete ! in Checker<'p>::check_builtin`; `src/check/places.rs:126:13: delete match arm Ty::Error | Ty::NewQueue in Checker<'p>::queue_place`)
//~ ERROR R-ContCapture @13
//~ ERROR W-Name @13
//~ ERROR R-ContCapture @15
//~ ERROR W-Name @15
//~ ERROR W-Type @16
//~ UNCHECKED ill-formed
effect Ask { once op ask() -> Int; }
handler Park for Ask {
    once ask() cont k {
        push(nowhere,
             k);
        push(nowhere,
             5);
        0
    }
}
fn main() -> Int { with a = Park { a.ask() } }
//| effect Ask { once op ask() -> Int; }
//| handler Park for Ask {
//|     once ask() cont k {
//|         push(nowhere,
//|              k);
//|         push(nowhere,
//|              5);
//|         0
//|     }
//| }
//| fn main() -> Int { with a = Park { a.ask() } }
