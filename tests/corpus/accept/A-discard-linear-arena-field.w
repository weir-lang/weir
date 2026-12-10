// corpus.md §5.K.15 A-discard-linear-arena-field ✅ A linear value whose field holds an `Arena` owner may be `discard`ed

// an arena owner is `forget`, and only an unreleased tracked owner is abandoned. The explicit-drop monitor's `abandoned` must not treat every owner as one. (kills `src/interp.rs:2136:20: replace match guard … with true`, `src/interp.rs:2137:21: replace && with ||`, `src/interp.rs:2136:42: replace == with !=`)
//~ OUTCOME value 1
struct L: linear { a: Arena }
fn main[al: Alloc]() -> Int {
    let l = L { a: arena[al]() };
    discard l;
    1
}
//| let l = L { a: arena() }; discard l;
