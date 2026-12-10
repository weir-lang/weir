// corpus.md §5.K.149 R-field-loop-no-variant-init ❌ R-Init: a variant loop initialises `x`, but `Void` has no variant, so `x` is read uninitialised after it
// The field-loop form of R-for-init-empty-range: the loop ended on its back edge's initialisation (decision 8720).
//~ ERROR R-Init @8
//~ UNCHECKED ill-formed
fn g<T: reflect>() -> Int {
    let x: Int = uninit;
    comptime for v in variants<T>() { x = 1 };
    x
}
enum Void: forget {}
fn main() -> Int { g<Void>() }
