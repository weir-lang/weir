// corpus.md §5.W.16 A-const-frozen-struct-enum ✅ W-Const: `const`s of `forget` structs and enums, one built from another

// A `forget copy` struct, an enum whose payloads are that struct, and `Option<u8>` are frozen (W-Const clause 1); `SEG` is built from `ORIGIN`, and each use is a fresh copy. Value 0 + 3 + 4 + 7 = 14.
// --- shared setup ---
struct Point: forget copy { x: i32, y: i32 }
enum Shape: forget copy { Dot(Point), Line(Point, Point) }
// --- case ---
//~ OUTCOME value 14
const ORIGIN: Point = Point { x: 0i32, y: 0i32 };
const SEG: Shape = Line(ORIGIN, Point { x: 3i32, y: 4i32 });
const MAYBE: Option<u8> = Some<u8>(7u8);
fn main() -> i32 {
    let m = match MAYBE { Some(v) => from<u8, i32>(v), None => 0i32 };
    match SEG { Dot(p) => p.x, Line(a, b) => a.x +% b.x +% b.y +% m }
}
//| const ORIGIN: Point = Point { x: 0, y: 0 };
//| const SEG: Shape = Line(ORIGIN, Point { x: 3, y: 4 });
//| const MAYBE: Option<u8> = Some(7);
