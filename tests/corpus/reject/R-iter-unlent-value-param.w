// corpus.md §5.W.17 R-iter-unlent-value-param ❌ R-Escape: an unlent op's value parameter `x: Self_`, instantiated at `&B`, is handed back by a generic clause; the perform keeps what the argument holds, the borrow of `b`, so a use after `destroy b` is R-Escape (decision 4094)
// R-HandOut clause 7 decides by the declaration: only a parameter declared a borrow lends its referent's contents instead of itself, so `h.use_(&b)` at `Self_ = &B` holds `b`. A draft that read the instantiated parameter type (`&B`, a borrow) took the result to hold only what `b` holds, and accepted this program. Unchecked, `r.n` reads `b` after it was destroyed.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
effect Use<Self_> { tail op use_(x: Self_) -> Self_; }
handler UG<T> for Use<T> { tail use_(x: T) { x } }
canon<T> Use<T> = UG<T>;
struct B: destruct { n: Int } drop { event("drop") }
fn main() -> Int {
    let b = B { n: 7 };
    let r = with h = canon Use<&B> { h.use_(&b) };
    destroy b;
    r.n
}
