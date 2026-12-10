// corpus.md §5.R.9 R-group-once-join-linear-table ❌ W-Type, R-Edge: a `once` clause joins a group of a `linear` table: its `cont k` is `once`, which a `linear` table does not take (only a `linear` clause's `k` fits a `once` table)

// R-Device clauses 1 and 15. The `Group` local in `main` is W-Type too. Unchecked, the join readies at once: the program returns 0.
//~ ERROR W-Type @15
//~ ERROR W-Type @32
//~ ERROR R-Edge @33
//~ UNCHECKED outcome
effect J {
    tail op open() -> Group;
    once op wait(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
}
handler EJ(s: Slots[Unit, linear]) for J shared cross {
    tail open() { slot_group(self.s) }
    once wait(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with j = EJ(slots[al]()) {
        let g = j.open();
        j.wait(&g);
        j.close(g);
        ()
    };
    0
}
