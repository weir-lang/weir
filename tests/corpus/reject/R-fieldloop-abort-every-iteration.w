// corpus.md §5.K.34 R-fieldloop-abort-every-iteration ❌ W-ExplicitDrop: a field loop whose every iteration aborts still carries its abort to the `with`, where `r` is consumed on one path only
// Each iteration throws, so the loop leaves only through `t`'s clause: its flow after the loop is the head's, and the aborts it recorded reach the `with` with `r` live, while the fall-through path destroys it (W-FieldLoop, a bounded loop that may run no iteration). Unchecked, the abort skips `destroy r`. (kills `src/check/expr.rs:1386:25: delete field aborted from struct Flow expression in Checker<'p>::check_loop`)
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct P: forget copy { x: Int, y: Int }
struct R: destruct { tag: Str } drop { event(self.tag) }
handler Catch for Throw { raise throw(m: Str) { event(m); 0 } }
fn main() -> Int {
    let r = R { tag: "r" };
    let n = with t = Catch {
        comptime for g in fields<P>() { t.throw("x") };
        destroy r;
        1
    };
    n
}
