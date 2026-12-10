// corpus.md §5.V R-binder-self-let ❌ W-Name A `let` in drop glue spelled `self` shadowed the glue's `self` at run time while the checker read every `self.q` as the glue's field (decision 271; object-liveness when run unchecked)
//~ ERROR W-Name @7
//~ UNCHECKED violation object-liveness
struct D: destruct {
    q: Queue[Unit, once],
} drop {
    let self = self.q;
    drop_empty(self);
    self.q = queue();
    drop_empty(self.q)
}
fn main() -> Unit {
    let d = D { q: queue() };
    destroy d
}
