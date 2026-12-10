// corpus.md §5.V R-generic-unmet-cont ❌ R-Linear
// Leaving a generic wrapper `Wrap<Cont[Unit, once]>` unconsumed at scope exit fires the `linear` monitor in `unmet` because the held continuation is `ContState::Fresh`.
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
struct Wrap<T: linear>: forget { v: T }
effect Park { once op park() -> Unit; }
handler H for Park {
    once park() cont k {
        let w = Wrap<Cont[Unit, once]> { v: k };
        ()
    }
}
fn main() -> Unit { with p = H { p.park() } }
