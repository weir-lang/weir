effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db { tail log(m: Str) { event(m) } fallible query(n: Int) { n } }
pub fn undo[db: Db]() -> Unit { db.log("undo") }
pub fn load[db: Db](n: Int) -> Int { db.log("load"); db.query(n) }
fn main() -> Int { with db = Conn { undo[db](); load[db](1) } }
