// corpus.md §5.R.8 A-env-exit-root ✅ W-Root clause 4: in the simulated world the root's `Env` has no argument, no variable, no listed variable and no program name (`Err(2)`), a name holding `=` is `EINVAL`, and the root's `Exit.exit(3)` unwinds `main` through its guard before the run ends `exit 3`
// `exit` is a `raise` op: the A edge to the root runs the `on_abort` guard (trace `guard`), so cleanup is not skipped (decision 4136); the code after the perform never runs.
//~ OUTCOME exit 3
//~ TRACE no argument, no variable, bad name: EINVAL, no listed variable, no program name, guard
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => 0, Err(e) => e }
}
fn main[en: Env, ex: Exit, p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let var: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut var), 0, "HOME");
    let bad: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut bad), 0, "A=B");
    if code(en.arg(0usize, array_view_mut(&mut b))) == 2 { event("no argument") } else { event("wrong") };
    if code(en.var(array_view(&var), array_view_mut(&mut b))) == 2 { event("no variable") } else { event("wrong") };
    if code(en.var(array_view(&bad), array_view_mut(&mut b))) == 22 { event("bad name: EINVAL") } else { event("wrong") };
    if code(en.var_at(0usize, array_view_mut(&mut b))) == 2 { event("no listed variable") } else { event("wrong") };
    if code(en.program(array_view_mut(&mut b))) == 2 { event("no program name") } else { event("wrong") };
    { ex.exit(3u8) } on_abort { event("guard") };
    event("after");
    0
}

//| // surface A-env-exit-root
//| // The simulated world's `Env` has no argument, no variable, no listed variable and no program
//| // name; `exit` unwinds through the guard.
//| fn code(r: Result<usize, Int>) -> Int {
//|     match r {
//|         Ok(n) => 0,
//|         Err(e) => e,
//|     }
//| }
//|
//| fn main() -> Int with Env, Exit, Panic {
//|     let b = [0u8; 4];
//|     let var = [0u8; 4];
//|     var.put_str(0, "HOME");
//|     let bad = [0u8; 3];
//|     bad.put_str(0, "A=B");
//|     if code(Env.arg(0usize, &mut b)) == 2 { event("no argument") } else { event("wrong") };
//|     if code(Env.var(&var, &mut b)) == 2 { event("no variable") } else { event("wrong") };
//|     if code(Env.var(&bad, &mut b)) == 22 { event("bad name: EINVAL") } else { event("wrong") };
//|     if code(Env.var_at(0usize, &mut b)) == 2 { event("no listed variable") } else { event("wrong") };
//|     if code(Env.program(&mut b)) == 2 { event("no program name") } else { event("wrong") };
//|     { Exit.exit(3u8) } on_abort { event("guard") };
//|     event("after");
//|     0
//| }
