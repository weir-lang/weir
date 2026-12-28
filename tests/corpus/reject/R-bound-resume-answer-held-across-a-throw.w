// corpus.md §5.G R-bound-resume-answer-held-across-a-throw ❌ R-Bound: the clause throws while it holds what the `resume` answered, an `Arena` of the continuation, with no guard
//~ ERROR R-Bound @32
//~ UNCHECKED violation object-liveness
effect Peek {
    tail op peek() -> &Int;
}
handler P(n: Int, mut b: Int) for Peek {
    tail peek() { &self.n }
}
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) {
        let r = p.peek();
        up.alloc(l)
    }
    tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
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
        e.throw("x")
    }
}
fn ended[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] {
    let a = arena[t]();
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
} }
fn main[al: Alloc]() -> Int { ended[al]() }
