// corpus.md §5.V R-generic-unmet-queue ❌ R-Linear
// Leaving a generic wrapper `Wrap<Queue[Unit, once]>` unconsumed at scope exit fires the `linear` monitor in `unmet`.
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct Wrap<T: linear>: forget { v: T }
fn main() -> Unit {
    let q: Queue[Unit, once] = queue();
    let w = Wrap<Queue[Unit, once]> { v: q };
    ()
}
