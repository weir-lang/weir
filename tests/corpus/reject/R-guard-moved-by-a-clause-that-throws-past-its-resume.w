// corpus.md §5.K.17 R-guard-moved-by-a-clause-that-throws-past-its-resume ❌ W-GuardMoved: the body of an `on_abort` answers an owner, and a clause of its `with` throws after the `resume`: the guard names what is gone (decision 16992)
//~ ERROR W-GuardMoved @38
//~ UNCHECKED violation object-liveness
effect Peek {
    tail op peek() -> &Int;
}
handler P(n: Int, mut b: Int) for Peek {
    tail peek() { &self.n }
}
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) {
        let r = p.peek();
        up.free(m)
    }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Q {
    once op a() -> Unit;
}
handler Catch for Throw {
    raise throw(m: Str) { 0 }
}
handler Done[e: Throw, al: Alloc] for Q {
    once a() cont k {
        let r = resume k(());
        destroy r;
        e.throw("x")
    }
}
fn ended[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] {
    let z = with c = Catch { 7 };
    z
}
} }
fn plain[al: Alloc]() -> Int {
    let a = arena[al]();
    let z = with c = Catch {
        let d = with h = Done[c, al] {
            h.a();
            a
        } on_abort { with a {
            let b = rc[a.alloc](5);
            destroy b
        }
        };
        1
    };
    z
}
fn main[al: Alloc]() -> Int { ended[al]() +% plain[al]() }
