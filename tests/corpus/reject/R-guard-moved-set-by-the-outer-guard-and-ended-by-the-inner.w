// corpus.md §5.G R-guard-moved-set-by-the-outer-guard-and-ended-by-the-inner ❌ W-GuardMoved: the guard sets `b`, which is gone by then, and only a guard within it would end the new one
//~ ERROR W-GuardMoved @7
//~ UNCHECKED violation explicit-drop
fn main[al: Alloc, fr: Free, t: Throw]() -> Unit {
    let b = new[al] (1);
    destroy[fr] b;
    { t.throw("d") } on_abort { b = new[al] (0); { () } on_abort { destroy[fr] b } }
}
