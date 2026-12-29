// corpus.md §5.K.17 R-linear-answer-of-any-type-is-left ❌ R-Linear: what a `resume` answers in a clause is of a type that may be `linear`: a scope that ends with it leaks it (decision 16992)
//~ ERROR R-Linear @18
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
handler Bk[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) {
        poke(1);
        up.free(m)
    }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect K {
    linear op a() -> Unit;
}
handler Done[pr: Process, al: Alloc] for K {
    linear a() cont k {
        if false { pr.abort() } else {
            let r = resume k(());
            ()
        };
        pr.abort()
    }
}
limit soft = names only {Alloc, Free, Process, K} ground {heap, block, halt};
fn main[pr: Process, al: Alloc unpinned]() -> Unit { with bk = Bk[al] {
    let a = arena[bk]();
    let y = alloc_ref(a, ());
    let x = within soft { with h = Done[pr, al] {
        h.a();
        a
    }
    };
    destroy x
}
}
