// corpus.md §5.L.3 R-ghost-gets-callee-linear ❌ R-Linear

// `alloc_ref` computes `E`'s drop row before `main` calls `bad` directly; that call is still checked (linear monitor). `alloc_ref` computes `E`'s drop row first, which checks `E`'s glue as a ghost; the later direct call of `bad` must still be checked.
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
struct L: linear { n: Int }
fn bad() -> Unit { let l = L { n: 1 }; () }
struct E: destruct { n: Int } drop { bad() }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let e = alloc_ref(t, E { n: 1 });
    bad();
    destroy t
}
//| let e = alloc_ref(t, E { n: 1 }); bad();
