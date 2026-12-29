// corpus.md §5.K.17 A-linear-clause-resumes-in-a-guard-that-loops ✅ a `with` in drop glue whose clause goes on past its `resume` into a guard: what is asked of the acts up to the last of a unit is of no other unit's; found by the mutate fuzz (decision 16992)
//~ OUTCOME value ()
effect Lg { }
effect P {
    once op a() -> Unit;
}
handler Done[al: Alloc] for P {
    once a() cont k {
        let r = resume k(());
        if false {
            destroy r;
        } else { () };
        { loop {} } on_abort { { destroy r } on_abort { if false {
            destroy r;
        } else { () } } }
    }
}
struct W<T>: destruct { v: Str } drop[lg: Lg, al: Alloc terminates] {
    let w = with h = Done[al] {
        h.a();
        self.v
    };
    destroy[lg, al] w
}
fn main() -> Unit { () }
