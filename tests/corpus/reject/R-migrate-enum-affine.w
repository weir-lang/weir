// corpus.md §5.T R-migrate-enum-affine ❌ R-Migrate
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
enum Pin: forget affine { Here(Int), There }
fn main() -> Int {
    let p = Here(3);
    with io = WorkStealing {
        io.readable();
        match p { Here(n) => n, There => 0 }
    }
}
