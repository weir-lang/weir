// corpus.md §5.W.27 A-export-text ✅ R-ExportType clause 2: an export answers C a `Str`, a pointer to static bytes that end in a NUL, as C has its own literals
// Natively the linked handler calls `kind_name` by its address, as a C host does, and `strlen` finds each text's end; under the interpreter its model says how long they are.
//~ OUTCOME value 12
export "C" fn kind_name(n: i32) -> Str { if n == 0i32 { "none" } else { "handle\u{e9}" } }
extern "C" fn call_name(run: Ptr[foreign] u8, n: i32) -> Ptr[foreign] u8 with { block } link *run;
extern "C" fn c_len(p: Ptr[foreign] u8) -> usize with { block } link "strlen";
effect Host { tail op length(n: i32) -> usize; }
handler InC for Host link shared {
    tail length(n: i32) { c_len(call_name(fn_addr("kind_name"), n)) }
}
handler ByHand for Host model shared {
    tail length(n: i32) { if n == 0i32 { 4usize } else { 8usize } }
}
fn main[h: Host]() -> Int {
    let a = kind_name(0i32);
    wrap<usize, Int>(h.length(0i32) +% h.length(1i32))
}
