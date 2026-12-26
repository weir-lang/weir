// corpus.md §5.K.207 R-envelope-inner-canonical-row ❌ R-Envelope: a function hands a `once` op a closure that performs on a canonical capability, whose clause aborts by what the installation was given, a handler inside the op's `with`
// A clause takes an edge by what its installation gives it (R-Canon clause 4), so the function's callers are told of it as of an op it performs.
//~ ERROR R-Envelope @40
//~ UNCHECKED violation ambient
effect Ask {
    once op ask(f: fn() -> Int) -> Int;
}

handler Asker for Ask shared {
    once ask(f: fn() -> Int) cont k {
        let x = f() on_abort { cancel k };
        resume k(x)
    }
}

effect go__F__E {
    fallible op __row() -> Unit;
}

fn go<F: canon(Fn0__std__fun__row_go__F__E<Int>)>[c: Ask, __row_F: go__F__E](f: F) -> Int {
    let __t1 = c.ask(|| -> Int {
        with __h1 = canon Fn0__std__fun__row_go__F__E<F, Int>[__row_F] { __h1.call(&mut f) }
    }) on_abort {
        destroy f;
    };
    destroy f;
    __t1
}

effect Quit {
    fallible op quit() -> Int;
}

handler Q for Quit {
    fallible quit() { abort(7) }
}

fn main() -> Int {
    with __h1 = Asker {
        with __h2 = Q { go__row_1_4Quit<Clo__740_1>[__h1, __h2](Clo__740_1 {}) }
    }
}

effect Fn0__std__fun__Clo__740_1__E {
    fallible op __row() -> Unit;
}

struct Clo__740_1: forget copy {}

handler Fn0__std__fun__Clo__740_1[__cr_Quit: Quit] for Fn0__std__fun__row_Quit<Clo__740_1, Int> {
    fallible call(__self: &mut Clo__740_1) { __cr_Quit.quit() }
}

canon Fn0__std__fun__row_Quit<Clo__740_1, Int> = Fn0__std__fun__Clo__740_1;

fn go__row_1_4Quit<F: canon(Fn0__std__fun__row_Quit<Int>)>[c: Ask, __row_F__Quit: Quit](f: F) -> Int {
    let __t1 = c.ask(|| -> Int {
        with __h1 = canon Fn0__std__fun__row_Quit<F, Int>[__row_F__Quit] { __h1.call(&mut f) }
    }) on_abort {
        destroy f;
    };
    destroy f;
    __t1
}

effect Fn0__std__fun<Self_, R> {
    tail op call(__self: &mut Self_) -> R row {};
}

effect Fn0__std__fun__row_Quit<Self_, R> {
    fallible op call(__self: &mut Self_) -> R row {Quit};
}

effect Fn0__std__fun__row_go__F__E<Self_, R> {
    fallible op call(__self: &mut Self_) -> R row {go__F__E};
}
