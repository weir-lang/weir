// corpus.md §5.K.33 R-cont-with-result-break ❌ R-ContCapture: a clause value that holds its own continuation through a `break` still outlives the state
// (kills `src/check/expr.rs:1344:29: delete field owner from struct ExprInfo expression in Checker<'p>::check_loop`) the `break` value keeps its owner (`Own`), so R-cont-with-result holds through a `loop`.
//~ ERROR R-ContCapture @5
effect Park { once op park() -> Unit; }
handler Out for Park { once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); loop { break q } } }
fn main() -> Unit {
    let q = with p = Out { p.park(); queue() };
    drop_empty(q)
}
