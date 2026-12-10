// corpus.md §5.W.16 A-const-array-aggregate ✅ W-Const: a `const` array of structs holding enums, a struct holding an array, an enum holding an array (decision 8930)
// `OPS` is an array of `forget copy` structs whose fields are an `Int` and an enum, as a surface `[(Int, Op); n]` is; `WINDOW` a struct holding an `Array[4] Int`; `SHAPE` an enum whose payload is an array. Each is frozen because its elements and fields are (W-Const clause 1). Value: the operations of `OPS` applied in order to 0 (+5, -2, +10: 13), plus `WINDOW.xs[3]` (40), plus `SHAPE`'s element 1 (7): 60.
// --- shared setup ---
enum Op: forget copy { Add, Sub }
struct Step: forget copy { n: Int, op: Op }
struct Window: forget copy { len: usize, xs: Array[4] Int }
enum Shape: forget copy { Flat, Bumps(Array[2] u8) }
// --- case ---
//~ OUTCOME value 60
const OPS: Array[3] Step = [Step { n: 5, op: Add }, Step { n: 2, op: Sub }, Step { n: 10, op: Add }];
const WINDOW: Window = Window { len: 4usize, xs: [10, 20, 30, 40] };
const SHAPE: Shape = Bumps([3u8, 7u8]);
fn main() -> Int {
    let acc: Int = 0;
    for i in 0usize..3usize {
        let t = OPS;
        let s = array_get(&t, i);
        acc = match s.op { Add => acc +% s.n, Sub => acc -% s.n }
    };
    let w = WINDOW;
    let b = match SHAPE { Flat => 0u8, Bumps(xs) => array_get(&xs, 1usize) };
    acc +% array_get(&w.xs, 3usize) +% from<u8, Int>(b)
}
//| const OPS: [(i64, Op); 3] = [(5, Op::Add), (2, Op::Sub), (10, Op::Add)];
//| const WINDOW: Window = Window { len: 4, xs: [10, 20, 30, 40] };
