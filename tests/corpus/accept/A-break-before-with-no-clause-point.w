// corpus.md §5.K.163 A-break-before-with-no-clause-point ✅ W-GuardMoved: a `break` taken before a `with` does not take that `with`'s clause point, so an abort from `K`'s clause does not run the guard around it on the `break`'s path, where `a` is destroyed
// Decision 1660's survivor `&&` → `||` in `crossing_exits`: the exits a `with` hands its clause point (ω_esc) are those that crossed it, which ended the scopes out to it. The loop's exits are joined by target, so the first `break`, recorded before `K`'s `with`, is in the flow there too; under the mutant its path took `K`'s clause point, whose abort to `Catch` ran the `on_abort` guard on it, after `destroy a` (W-GuardMoved @14). Value 0 on the default path (`K`'s clause throws to `Catch`), 1 on the other.
//~ OUTCOME value 0
//~ OUTCOMES value 0 | value 1
effect Y { once op y() -> Unit; }
handler K[t: Throw] for Y { once y() cont k { cancel k; t.throw("c") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
struct D: destruct { n: Int }
fn main() -> Int {
    with t = Catch {
        let a = D { n: 1 };
        loop {
            if coin() { destroy a; break } else { () };
            with k = K[t] { k.y() } on_abort { destroy a };
            destroy a;
            break
        };
        1
    }
}
