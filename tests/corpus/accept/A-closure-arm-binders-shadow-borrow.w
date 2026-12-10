// corpus.md §5.K.147 A-closure-arm-binders-shadow-borrow ✅ R-Loan: a closure's `match` arm binder, `[v](p)` binder of a variant `match` and `comptime match` binder spelled like an outer borrow bind locals of the body, no capture: each closure, handed on beside `&mut n`, holds no loan of `n` (decision 7749; value 7)

// What a closure takes from outside is its body's free names (`check::free_names`): an arm binds its pattern's names over the arm alone, after its scrutinee (`Free::expr`'s `Match`, `VariantMatch` and `ReflectMatch` arms). With an arm's binders not in scope, each body's use of `q` or `p` named the outer borrow of `n`, so the closure captured it and `run` was handed a reader of `n` beside `&mut n` (R-Loan): the landing pass of decision 7746 left deleting each of the three arms unkilled (mutants.land/883364ec-7fe277dc.txt), and spikes/r7600-capture-scope/hunt.py, which kills the `match` one, has no variant or reflected `match` form.
//~ OUTCOME value 7
enum Sh: forget copy { Dot(Int), Seg(Int, Int) }
fn run(f: fn(&mut Int) -> Unit, w: &mut Int) -> Unit { f(w) }
fn arm() -> Int {
    let n = 0;
    let q = &n;
    let x0 = *q;
    run(|w: &mut Int| -> Unit { match Some<Int>(5) { Some(q) => { *w = q; }, None => () } }, &mut n);
    x0 +% n
}
fn variant_arm() -> Int {
    let n = 0;
    let p = &n;
    let x0 = *p;
    let s = Seg(1, 2);
    let t = Seg(3, 4);
    run(|w: &mut Int| -> Unit {
        comptime match &s {
            [v](a) => match &t {
                [v](p) => { comptime for f in v.fields() { let r = &p.[f]; }; *w = 1; },
                _ => (),
            },
        }
    }, &mut n);
    x0 +% n
}
fn reflected_arm() -> Int {
    let n = 0;
    let p = &n;
    let x0 = *p;
    let s = Seg(1, 2);
    run(|w: &mut Int| -> Unit {
        comptime match &s {
            [v](p) => { comptime for f in v.fields() { let r = &p.[f]; }; *w = 1; },
        }
    }, &mut n);
    x0 +% n
}
fn main() -> Int { arm() +% variant_arm() +% reflected_arm() }
