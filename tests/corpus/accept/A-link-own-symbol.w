// corpus.md §5.W.27 A-link-own-symbol ✅ W-Link clause 3: an extern may link a symbol the program itself defines, an export's or a `static`'s, at the same C type, as a C unit may declare what it also defines
// Modules that reach each other by C names compile as parts or as one program. Natively `c_triple` calls the export through its symbol, and `seen` and `count` are one cell; the interpreter runs the model, and reads the same cell.
//~ OUTCOME value 4205
export "C" fn triple(n: i32) -> i32 link "own_triple" { n *% 3i32 }
extern "C" fn c_triple(n: i32) -> i32 with {} link "own_triple" { n *% 3i32 }
extern static seen: Int link "own_count";
static count: Int link "own_count";
fn main() -> Int {
    unsafe { ptr_write(seen(), 5) };
    let n = unsafe { ptr_read(count()) };
    from<i32, Int>(c_triple(14i32)) *% 100 +% n
}
