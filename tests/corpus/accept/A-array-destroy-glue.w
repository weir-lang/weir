// corpus.md §5.W.25 A-array-destroy-glue ✅ R-DropRow: an array of elements with drop glue is `destruct` as its element is; `destroy` runs each element's glue in index order, and `array_replace` hands back the old element without running its glue (decision 4350)
// The log appends each destroyed id as a digit: the replaced element 2 first, then the array's 1, 9, 3. Value 2193.
//~ OUTCOME value 2193
effect Log { tail op note(n: Int) -> Unit; tail op total() -> Int; }
handler Acc(mut acc: Int) for Log {
    tail note(n: Int) { self.acc = self.acc *% 10 +% n }
    tail total() { self.acc }
}
struct D: destruct { id: Int } drop[l: Log] { l.note(self.id) }
fn main() -> Int {
    with l = Acc(0) {
        let a = [D { id: 1 }, D { id: 2 }, D { id: 3 }];
        let old = array_replace(&mut a, 1usize, D { id: 9 });
        destroy[l] old;
        destroy[l] a;
        l.total()
    }
}
