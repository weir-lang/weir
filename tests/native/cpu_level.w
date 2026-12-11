// `Isa.level()` natively (`cpu.rs`, systems.md §18.4 "A kernel chosen by level"): `rank` asks the
// level of the `Widest` arm it runs under, a constant of each of its instances, and `main` gives
// it as 0 for the baseline and 2, 3 or 4 for x86-64-v2, v3 or v4.
fn rank[i: Isa]() -> Int {
    match i.level() {
        Baseline => 0,
        X86V2 => 2,
        X86V3 => 3,
        X86V4 => 4,
    }
}
fn main() -> Int { with i = Widest() { rank[i]() } }
