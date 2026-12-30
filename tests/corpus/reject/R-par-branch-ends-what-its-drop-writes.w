// corpus.md §5.K.103 R-par-branch-ends-what-its-drop-writes ❌ R-Par: a branch of a `par` destroys a value whose `drop` writes by an `&mut` that the branches share, another reads the place
// Glue writes where it runs, in a branch as elsewhere (R-Par clause 5, R-Spawn clause 13; decision 17168).
//~ ERROR R-Par @11
//~ UNCHECKED violation data-race
effect E { tail op go() -> Unit; }
struct D: destruct { t: &mut Int } drop { *self.t = 5 }
handler A[th: Threads] for E shared cross {
    tail go() {
        let s = 0; let r = &mut s;
        par[th] i in 0..2 {
            if i == 0 { let d = D { t: r }; destroy d } else { let z = s; () }
        };
        ()
    }
}
fn main[th: Threads]() -> Int { with e = A[th] { e.go() }; 0 }
