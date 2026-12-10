// corpus.md §5.K.203 R-within-backing-atom-outside ❌ R-BoundSupply clause 7: a `within` block within `names only {Signal} ground {heap, block, halt}` allocates through an arena made outside it over the root `Alloc`
// (kills `src/check/calls.rs:3204:24: delete ! in Checker<'p>::within_check`; decision 6325) R-rt-within-owner-backing with a limit that admits the root `Alloc`'s clause row but not its atom: the block runs the backing without charging it, so the backing's atom is held to the limit with its row. The mutant held the atom only for a capability the block uses directly and accepted this.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
limit plain = names only {Signal} ground {heap, block, halt};
struct Voice: destruct { pitch: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { within plain { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t } }
}
