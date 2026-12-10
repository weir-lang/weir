// corpus.md §5.K.13 R-migrate-resume-value-crosses ❌ R-Migrate: a `strict` clause that `migrate()`s hands its continuation an `Rc` made on its own thread: the value crosses to wherever the continuation runs (decision 13651; review probe v1b.w)

//~ ERROR R-Migrate @6
//~ UNCHECKED violation migration
effect G { once op get() -> Rc[_] Int; }
handler Gs[al: Alloc] for G shared strict { once get() cont k { migrate(); resume k(rc[al](1)) } }
fn main[al: Alloc]() -> Int {
    with g = Gs[al] { let r = g.get(); let v = *r; destroy r; v }
}
