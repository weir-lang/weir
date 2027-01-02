// corpus.md §5.W.27 R-export-handle ❌ R-ExportHandle: a type declared `export "C"` holds nothing that ends with a call, that one thread alone may use or that may not move, is not generic, and is ended by some export where one answers it
//~ ERROR R-ExportHandle @8
//~ ERROR R-ExportHandle @9
//~ ERROR R-ExportHandle @10
//~ ERROR R-ExportHandle @11
//~ ERROR R-ExportHandle @12
//~ ERROR R-ExportHandle @13
export "C" struct Slice2: destruct { text: &Slice u8, n: Box[heap] Int }
export "C" struct Raw: forget { p: Ptr[heap] Int, on: Bool }
export "C" struct Pad: destruct { scratch: Arena, n: Int }
export "C" struct Lost: destruct { n: Box[heap] Int }
export "C" struct Pair<T>: destruct { a: T, b: T }
export "C" enum Stuck: forget fix { Here, There(Int) }
export "C" fn lost[a: Alloc[heap]]() -> Lost { Lost { n: new[a] (1) } }
export "C" fn read(l: &Lost) -> Int { *l.n }
fn main() -> Int { 0 }
