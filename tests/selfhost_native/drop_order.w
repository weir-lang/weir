// What a `destroy` runs, in order: a `drop` block, a `return` in it included, then the fields it
// did not move out; a variant's payload; an array's elements; a box's value, then its block.
//~ OUTCOME value 21
struct Loud: destruct { name: Str } drop { event(self.name) }
struct Pair: destruct { a: Loud, b: Box[home] Loud } drop { event("pair") }
struct Early: destruct { on: Bool, a: Loud } drop { if self.on { event("early"); return () } else { () }; event("late") }
struct Taker: destruct { a: Loud, b: Loud } drop { let x = self.a; event("taken"); destroy x }
enum Shape: destruct { One(Loud), Many(Array[3] Loud), Chain(Box[home] Loud, Option<Box[home] Shape>), None_ }
fn loud(name: Str) -> Loud { Loud { name: name } }
fn main[al: Alloc]() -> Int {
    let p = Pair { a: loud("p.a"), b: new[al] Loud { name: "p.b" } };
    destroy p;
    let e = Early { on: true, a: loud("e.a") };
    destroy e;
    let l = Early { on: false, a: loud("l.a") };
    destroy l;
    let t = Taker { a: loud("t.a"), b: loud("t.b") };
    destroy t;
    let none = None_;
    destroy none;
    let many: Box[_] Shape = new[al] Many([loud("m0"), loud("m1"), loud("m2")]);
    let chain: Box[_] Shape = new[al] Chain(new[al] Loud { name: "c1" }, Some<Box[_] Shape>(many));
    let more = Chain(new[al] Loud { name: "c0" }, Some<Box[_] Shape>(chain));
    destroy more;
    let o: Option<Box[_] Loud> = Some<Box[_] Loud>(new[al] Loud { name: "o" });
    destroy o;
    let gone: Option<Box[_] Loud> = None<Box[_] Loud>();
    destroy gone;
    21
}
