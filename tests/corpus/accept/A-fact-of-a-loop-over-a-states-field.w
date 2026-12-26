// corpus.md §5.K.33 A-fact-of-a-loop-over-a-states-field ✅ a borrow of a field of `self`, or behind an `&mut` that one holds, points there: what else the clause writes ends no fact read through it
// The self-hosted checker had such a borrow point anywhere (decision 16610), so a write through a parameter ended the length that a loop over the field rests on.
//~ OUTCOME value 7
struct V: forget copy { len: Int }
struct Tree: forget copy { files: V, dirs: V }
effect List { tail op list(to: &mut V) -> Int; }
fn at(v: &V, i: Int) -> Int requires i < v.len { i }
fn note(to: &mut V, n: Int) -> Unit { to.len = n }
handler Held(tree: Tree, mut up: &mut Tree) for List {
    tail list(to: &mut V) {
        let n = 0;
        let c = &self.tree.files;
        for i in 0..c.len { n = n +% at(c, i); note(to, n) };
        let d = &mut self.up.dirs;
        for i in 0..d.len { n = n +% at(&*d, i); note(to, n) };
        n
    }
}
fn main() -> Int {
    let u = Tree { files: V { len: 1 }, dirs: V { len: 4 } };
    let to = V { len: 1 };
    with h = Held(Tree { files: V { len: 2 }, dirs: V { len: 1 } }, &mut u) { h.list(&mut to) }
}
