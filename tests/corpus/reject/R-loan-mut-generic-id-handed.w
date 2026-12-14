// corpus.md §5.S.4 R-loan-mut-generic-id-handed ❌ R-Loan: `id<&mut Pt>(&mut o)` beside `p = &o.x`, `id` a generic identity: a parameter the callee sees only at its type parameter `T` writes nothing, but `id` hands the `&mut` back in its result, so the call writes everything through it and ends `p`'s loan; the literal's use of `p` is R-Loan (decision 13705)
// `take` writes through `*k.w` and reads `*k.p`, which it receives as distinct storage. Base gave `id`'s parameter footprint none, the `&mut` left the call unactivated and the pair passed whole (decision 9394 judged it no hole). Rust refuses `&mut o` beside a live `&o.x` (E0502). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut Pt, p: &Int }
fn id<T>(x: T) -> T { x }
fn take(k: K) -> Int { (*k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    take(K { w: id<&mut Pt>(&mut o), p: p })
}
