// corpus.md §5.K.7 R-fnvalue-drop-glue ❌ W-FnValue

// A callback read out of a field has no summary; called from drop glue, its abort escaped R-DropRow (cleanup-escape monitor). A stored callback read out of a field has no summary; calling it from drop glue would hide its A edge from R-DropRow.
//~ ERROR W-FnValue @7
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct CbNode: destruct { on_drop: fn() -> Unit } drop { let f = self.on_drop; f() }
fn main() -> Unit {
    with t = Catch {
        let n = CbNode { on_drop: || -> Unit { t.throw("in drop") } };
        destroy n
    }
}
//| struct CbNode: destruct { on_drop: fn() -> Unit } drop { let f = self.on_drop; f() }
