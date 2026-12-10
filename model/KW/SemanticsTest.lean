/-
Checks of `KW.Semantics` on hand-written Kernel W programs: one per transition family and per
monitor the fragment can reach without a checker.
-/
module

public meta import KW.Semantics

@[expose] public section

namespace KW.SemanticsTest

open KW

meta def l : Nat := 1

meta def mainFn (body : Expr) (caps : List CapParam := []) : FnDecl :=
  { name := "main", caps, params := [], ret := .unit, body, line := l }

meta def prog (body : Expr) (caps : List CapParam := []) (structs : List StructDecl := [])
    (effects : List EffectDecl := []) (handlers : List HandlerDecl := [])
    (fns : List FnDecl := []) : Program :=
  { effects, structs, handlers, fns := mainFn body caps :: fns }

meta def cat (r : RunResult) : String :=
  match r with
  | .outcome (.value s) _ => s!"value {s}"
  | .outcome (.unwind m) _ => s!"unwind {m}"
  | .outcome (.halt m) _ => s!"halt {m}"
  | .violation m _ _ => s!"violation {m.name}"
  | .inconclusive => "inconclusive"
  | .illFormed _ => "ill-formed"

meta def run (p : Program) : String := cat (runPath p 10000 []).1

meta def judged (p : Program) : String :=
  match (explore p 10000 1024).stopped with
  | some (_, r) => cat r
  | none => run p

meta def lin : StructDecl := { name := "L", destr := .linear, copy := false, drop := none, line := l }
meta def glue : StructDecl :=
  { name := "G", destr := .destruct, copy := false, drop := some (.event l (.str l "g")), line := l }

meta def var (x : String) : Expr := .read l (.var x)

-- Values and arithmetic.
#guard run (prog (.bin l .add (.int l 40) (.int l 2))) == "value 42"
#guard run (prog (.str l "a\"b")) == "value \"a\\\"b\""
#guard run (prog (.if_ l (.bin l .lt (.int l 1) (.int l 2)) (.bool l true) (.unit l))) ==
  "value true"
#guard run (prog (.bin l .add (.int l 9223372036854775807) (.int l 1))) ==
  "value -9223372036854775808"
#guard run (prog (.bin l .add (.bool l true) (.int l 1))) == "ill-formed"
#guard run (prog (var "x")) == "ill-formed"

-- Linear and needs-drop values at scope exit; `destroy` runs glue.
#guard run (prog (.let_ l "x" none (.structLit l "L") (.unit l)) (structs := [lin])) ==
  "violation linear"
#guard run (prog (.let_ l "x" none (.structLit l "L") (.discard l "x")) (structs := [lin])) ==
  "value ()"
#guard run (prog (.let_ l "x" none (.structLit l "L") (.destroy l "x")) (structs := [lin])) ==
  "violation linear"
#guard run (prog (.let_ l "x" none (.structLit l "G") (.unit l)) (structs := [glue])) ==
  "violation explicit-drop"
#guard run (prog (.let_ l "x" none (.structLit l "G") (.discard l "x")) (structs := [glue])) ==
  "violation explicit-drop"
#guard (runPath (prog (.let_ l "x" none (.structLit l "G") (.destroy l "x"))
  (structs := [glue])) 10000 []).1 == .outcome (.value "()") ["g"]
#guard run (prog (.let_ l "x" none (.structLit l "G")
  (.seq l (.destroy l "x") (.destroy l "x"))) (structs := [glue])) == "violation object-liveness"

-- A borrow outliving its local.
#guard run (prog (.let_ l "r" none (.let_ l "x" none (.int l 1) (.borrow l (.var "x")))
  (.read l (.deref (.var "r"))))) == "violation borrow-liveness"

-- The root handlers.
meta def throwCap : CapParam := { name := "t", effect := "Throw" }
meta def panicCap : CapParam := { name := "p", effect := "Panic" }
#guard run (prog (.perform l "t" "throw" [.str l "m"]) [throwCap]) == "unwind m"
#guard (runPath (prog (.perform l "p" "panic" [.str l "m"]) [panicCap]) 10000 []).1 ==
  .outcome (.halt "m") ["fatal:m"]
#guard run (prog (.perform l "t" "throw" [.str l "m"])) == "ill-formed"

-- Drop glue with capabilities: `destroy[caps]` passes them, `destroy` finds them at the site;
-- an abort out of glue is a cleanup escape.
meta def writeGlue : StructDecl :=
  { name := "W", destr := .destruct, copy := false, line := l,
    dropCaps := [{ name := "e", effect := "Stderr" }],
    drop := some (.perform l "e" "write" [.str l "g"]) }
meta def stderrCap : CapParam := { name := "s", effect := "Stderr" }
#guard (runPath (prog (.let_ l "x" none (.structLit l "W") (.destroyCaps l ["s"] "x")) [stderrCap]
  (structs := [writeGlue])) 10000 []).1 == .outcome (.value "()") ["stderr:g"]
#guard (runPath (prog (.let_ l "x" none (.structLit l "W") (.destroy l "x")) [stderrCap]
  (structs := [writeGlue])) 10000 []).1 == .outcome (.value "()") ["stderr:g"]
#guard run (prog (.let_ l "x" none (.structLit l "W") (.destroy l "x"))
  (structs := [writeGlue])) == "violation ambient"
meta def throwGlue : StructDecl :=
  { name := "T", destr := .destruct, copy := false, line := l,
    dropCaps := [{ name := "e", effect := "Throw" }],
    drop := some (.perform l "e" "throw" [.str l "g"]) }
#guard run (prog (.let_ l "x" none (.structLit l "T") (.destroyCaps l ["t"] "x")) [throwCap]
  (structs := [throwGlue])) == "violation cleanup-escape"

-- A user handler: `Op` with one op per kind.
meta def opEff (k : Kind) : EffectDecl :=
  { name := "E", ops := [{ kind := k, name := "op", params := [], ret := .int, line := l }], line := l }

meta def handler (k : Kind) (body : Expr) (cont : Option String := none) (shared := true)
    (fin : Option Expr := none) (caps : List CapParam := []) : HandlerDecl :=
  { name := "H", caps, fields := [], effect := "E", shared,
    clauses := [{ kind := k, op := "op", params := [], cont, body, line := l }],
    finallyCap := none, finBody := fin, finLine := if fin.isSome then l else 0, line := l }

meta def withH (body : Expr) (caps : List String := []) : Expr := .with_ l "c" "H" caps [] body

meta def hp (k : Kind) (clause : Expr) (body : Expr) (cont : Option String := none)
    (fin : Option Expr := none) (caps : List CapParam := []) (hcaps : List CapParam := [])
    (capArgs : List String := []) : Program :=
  prog (withH body capArgs) caps (effects := [opEff k])
    (handlers := [handler k clause cont (fin := fin) (caps := hcaps)])

meta def op : Expr := .perform l "c" "op" []

#guard run (hp .tail (.int l 7) (.bin l .add op (.int l 1))) == "value 8"
-- `raise` unwinds to the `with` and runs the clause there.
#guard run (hp .raise (.int l 7) (.bin l .add op (.int l 1))) == "value 7"
-- `abort(v)` leaves a fallible clause to its `with`.
#guard run (hp .fallible (.abort l (.int l 5)) (.bin l .add op (.int l 1))) == "value 5"
-- `abort` in a tail clause body is fine at run time: the clause is entered under `self`.
#guard run (prog (.abort l (.int l 1))) == "ill-formed"
-- Terminal clauses must not return.
#guard run (hp .terminal (.int l 7) op) == "violation terminal-return"
-- Capturing kinds: resume, a dropped continuation, resuming twice, cancel.
#guard run (hp .once (.resume l "k" (.int l 3)) (.bin l .add op (.int l 1)) (some "k")) ==
  "value 4"
#guard run (hp .once (.int l 3) (.bin l .add op (.int l 1)) (some "k")) == "violation resume"
#guard run (hp .once (.seq l (.resume l "k" (.int l 3)) (.resume l "k" (.int l 3)))
  (.bin l .add op (.int l 1)) (some "k")) == "violation object-liveness"
#guard run (hp .once (.cancel l "k") (.bin l .add op (.int l 1)) (some "k")) == "value ()"
-- `on_abort` guards run while a cancel unwinds; an abort escaping one is cleanup-escape.
#guard (runPath (hp .once (.cancel l "k") (.onAbort l op (.event l (.str l "guard")))
  (some "k")) 10000 []).1 == .outcome (.value "()") ["guard"]
#guard run (hp .once (.cancel l "k") (.onAbort l op (.perform l "t" "throw" [.str l "x"]))
  (some "k") (caps := [throwCap])) == "violation cleanup-escape"
-- `finally` runs at `with` exit, also on unwind.
#guard (runPath (hp .raise (.int l 7) op (fin := some (.event l (.str l "fin")))) 10000 []).1 ==
  .outcome (.value "7") ["fin"]
-- `self.f` outside a clause or `finally` is ill-formed.
#guard run (prog (.let_ l "r" none (withH (.borrow l (.selfField "f"))) (.unit l))
  (effects := [opEff .tail]) (handlers := [handler .tail (.int l 1)])) == "ill-formed"

-- Queues: a parked continuation must be resumed.
#guard run (prog (.let_ l "q" none (.queue l) (.unit l))) == "violation linear"
#guard run (prog (.let_ l "q" none (.queue l) (.dropEmpty l (.var "q")))) == "value ()"
#guard run (prog (.pop l (.var "q"))) == "ill-formed"

-- `coin()` paths: the violation is on the `true` path.
meta def coinLeak : Program :=
  prog (.if_ l (.coin l) (.let_ l "x" none (.structLit l "L") (.unit l)) (.unit l))
    (structs := [lin])
#guard run coinLeak == "value ()"
#guard judged coinLeak == "violation linear"
#guard (explore coinLeak 10000 1024).stopped.map (·.1) == some [true]
#guard (explore (prog (.if_ l (.coin l) (.coin l) (.coin l))) 10000 1024).paths == 4
#guard (explore (prog (.if_ l (.coin l) (.coin l) (.coin l))) 10000 1024).exhaustive
#guard !(explore (prog (.if_ l (.coin l) (.coin l) (.coin l))) 10000 3).exhaustive

-- Unbounded recursion runs out of fuel.
#guard run (prog (.call l "main" [] [] [])) == "inconclusive"

-- S6 R5: arena regions, on corpus cases exported by `weir kernel`; a rejected case's unchecked
-- run takes the reduced fuel, as tests/corpus.rs runs it.
open Lean in
meta def decodeJ (json : String) : Option Program :=
  (Json.parse json >>= fromJson? (α := Program)).toOption

meta def runJ (json : String) (fuel : Nat := 10000) : Option String :=
  (decodeJ json).map fun p =>
    match (explore p fuel 1024).stopped with
    | some (_, r) => cat r
    | none => cat (runPath p fuel []).1

/-- Every path's walk record (release and backing runs, by line). -/
meta def visitsJ (json : String) : Option (List (String × Nat)) :=
  (decodeJ json).map fun p => (explore p 1000000 1024).visits.flatten.eraseDups

/-- tests/corpus/reject/R-owner-destroyed-ref.w -/
meta def R_owner_destroyed_ref : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":6}],"drop":null,"dropCaps":[],"dropLine":0,"line":6}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":7}],"regions":[],"params":[],"ret":"int","retLine":0,"body":{"let_":{"line":8,"x":"a","ty":null,"e":{"arena":{"line":8,"c":"al"}},"body":{"let_":{"line":9,"x":"l","ty":null,"e":{"allocRef":{"line":9,"leak":false,"o":{"var":{"x":"a"}},"e":{"fieldLit":{"line":9,"name":"P","fields":[["x",9]],"args":[{"int":{"line":9,"n":1}}]}}}},"body":{"seq":{"line":10,"a":{"destroy":{"line":10,"x":"a"}},"b":{"seq":{"line":11,"a":{"unit":{"line":11}},"b":{"read":{"line":11,"p":{"field":{"p":{"var":{"x":"l"}},"f":"x"}}}}}}}}}}}},"line":7}]}"#

/-- tests/corpus/reject/R-arena-stores-box.w -/
meta def R_arena_stores_box : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":6}],"drop":null,"dropCaps":[],"dropLine":0,"line":6}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":7}],"regions":[],"params":[],"ret":"int","retLine":0,"body":{"let_":{"line":8,"x":"a","ty":null,"e":{"arena":{"line":8,"c":"al"}},"body":{"let_":{"line":9,"x":"r","ty":null,"e":{"activate":{"line":9,"o":"a","body":{"seq":{"line":9,"a":{"unit":{"line":9}},"b":{"allocRef":{"line":9,"leak":false,"o":{"var":{"x":"a"}},"e":{"new":{"line":9,"c":"a.alloc","e":{"fieldLit":{"line":9,"name":"P","fields":[["x",9]],"args":[{"int":{"line":9,"n":1}}]}}}}}}}}}},"body":{"seq":{"line":10,"a":{"unit":{"line":10}},"b":{"read":{"line":10,"p":{"field":{"p":{"var":{"x":"r"}},"f":"x"}}}}}}}}}},"line":7}]}"#

/-- tests/corpus/reject/R-owner-cap-arg-destroyed.w -/
meta def R_owner_cap_arg_destroyed : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":6}],"drop":null,"dropCaps":[],"dropLine":0,"line":6}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"work","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":7}],"regions":[],"params":[{"name":"n","ty":"int"}],"ret":"int","retLine":0,"body":{"let_":{"line":7,"x":"b","ty":null,"e":{"new":{"line":7,"c":"al","e":{"fieldLit":{"line":7,"name":"P","fields":[["x",7]],"args":[{"read":{"line":7,"p":{"var":{"x":"n"}}}}]}}}},"body":{"let_":{"line":7,"x":"v","ty":null,"e":{"read":{"line":7,"p":{"field":{"p":{"var":{"x":"b"}},"f":"x"}}}},"body":{"seq":{"line":7,"a":{"forget":{"line":7,"x":"b"}},"b":{"seq":{"line":7,"a":{"unit":{"line":7}},"b":{"read":{"line":7,"p":{"var":{"x":"v"}}}}}}}}}}}},"line":7},{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al_b","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":8}],"regions":[],"params":[],"ret":"int","retLine":0,"body":{"let_":{"line":9,"x":"a","ty":null,"e":{"arena":{"line":9,"c":"al_b"}},"body":{"seq":{"line":10,"a":{"unit":{"line":10}},"b":{"activate":{"line":10,"o":"a","body":{"seq":{"line":10,"a":{"unit":{"line":10}},"b":{"call":{"line":10,"f":"work","targs":[],"caps":["a.alloc"],"args":[{"seq":{"line":10,"a":{"destroy":{"line":10,"x":"a"}},"b":{"seq":{"line":10,"a":{"unit":{"line":10}},"b":{"int":{"line":10,"n":1}}}}}}]}}}}}}}}}},"line":8}]}"#

/-- tests/corpus/reject/R-alloc-outside-activation.w -/
meta def R_alloc_outside_activation : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":6}],"drop":null,"dropCaps":[],"dropLine":0,"line":6}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":7}],"regions":[],"params":[],"ret":"unit","retLine":0,"body":{"let_":{"line":7,"x":"s","ty":null,"e":{"arena":{"line":7,"c":"al"}},"body":{"let_":{"line":7,"x":"b","ty":null,"e":{"new":{"line":7,"c":"s.alloc","e":{"fieldLit":{"line":7,"name":"P","fields":[["x",7]],"args":[{"int":{"line":7,"n":1}}]}}}},"body":{"seq":{"line":7,"a":{"unit":{"line":7}},"b":{"destroy":{"line":7,"x":"b"}}}}}}}},"line":7}]}"#

/-- tests/corpus/accept/A-owner-guard-run-restores-active.w -/
meta def A_owner_guard_run_restores_active : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":4}],"drop":null,"dropCaps":[],"dropLine":0,"line":4}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"g","isPub":false,"tparams":[],"caps":[{"name":"t","effect":"Throw","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":5}],"regions":[],"params":[{"name":"n","ty":"int"}],"ret":"int","retLine":0,"body":{"seq":{"line":5,"a":{"unit":{"line":5}},"b":{"if_":{"line":5,"c":{"bin":{"line":5,"op":"lt","a":{"read":{"line":5,"p":{"var":{"x":"n"}}}},"b":{"int":{"line":5,"n":0}}}},"t":{"seq":{"line":5,"a":{"unit":{"line":5}},"b":{"perform":{"line":5,"c":"t","op":"throw","args":[{"str":{"line":5,"s":"neg"}}]}}}},"e":{"seq":{"line":5,"a":{"unit":{"line":5}},"b":{"read":{"line":5,"p":{"var":{"x":"n"}}}}}}}}}},"line":5},{"name":"f","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":6},{"name":"t","effect":"Throw","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":6}],"regions":[],"params":[{"name":"n","ty":"int"}],"ret":"int","retLine":0,"body":{"let_":{"line":7,"x":"s","ty":null,"e":{"arena":{"line":7,"c":"al"}},"body":{"seq":{"line":8,"a":{"unit":{"line":8}},"b":{"onAbort":{"line":8,"e":{"seq":{"line":8,"a":{"unit":{"line":8}},"b":{"activate":{"line":8,"o":"s","body":{"seq":{"line":8,"a":{"call":{"line":8,"f":"g","targs":[],"caps":["t"],"args":[{"read":{"line":8,"p":{"var":{"x":"n"}}}}]}},"b":{"let_":{"line":8,"x":"b","ty":null,"e":{"new":{"line":8,"c":"s.alloc","e":{"fieldLit":{"line":8,"name":"P","fields":[["x",8]],"args":[{"read":{"line":8,"p":{"var":{"x":"n"}}}}]}}}},"body":{"let_":{"line":8,"x":"v","ty":null,"e":{"read":{"line":8,"p":{"field":{"p":{"var":{"x":"b"}},"f":"x"}}}},"body":{"seq":{"line":8,"a":{"destroy":{"line":8,"x":"b"}},"b":{"seq":{"line":8,"a":{"unit":{"line":8}},"b":{"read":{"line":8,"p":{"var":{"x":"v"}}}}}}}}}}}}}}}}}},"guard":{"seq":{"line":8,"a":{"unit":{"line":8}},"b":{"unit":{"line":8}}}}}}}}}},"line":6},{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":10},{"name":"t","effect":"Throw","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":10}],"regions":[],"params":[],"ret":"int","retLine":0,"body":{"seq":{"line":10,"a":{"unit":{"line":10}},"b":{"call":{"line":10,"f":"f","targs":[],"caps":["al","t"],"args":[{"int":{"line":10,"n":2}}]}}}},"line":10}]}"#

/-- tests/corpus/accept/A-owner-moved.w -/
meta def A_owner_moved : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":5}],"drop":null,"dropCaps":[],"dropLine":0,"line":5}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":6}],"regions":[],"params":[],"ret":"int","retLine":0,"body":{"let_":{"line":7,"x":"a","ty":null,"e":{"arena":{"line":7,"c":"al"}},"body":{"let_":{"line":8,"x":"l","ty":null,"e":{"allocRef":{"line":8,"leak":false,"o":{"var":{"x":"a"}},"e":{"fieldLit":{"line":8,"name":"P","fields":[["x",8]],"args":[{"int":{"line":8,"n":1}}]}}}},"body":{"let_":{"line":9,"x":"a2","ty":null,"e":{"read":{"line":9,"p":{"var":{"x":"a"}}}},"body":{"let_":{"line":10,"x":"m","ty":null,"e":{"allocRef":{"line":10,"leak":false,"o":{"var":{"x":"a2"}},"e":{"fieldLit":{"line":10,"name":"P","fields":[["x",10]],"args":[{"int":{"line":10,"n":2}}]}}}},"body":{"seq":{"line":11,"a":{"unit":{"line":11}},"b":{"bin":{"line":11,"op":"add","a":{"read":{"line":11,"p":{"field":{"p":{"var":{"x":"l"}},"f":"x"}}}},"b":{"read":{"line":11,"p":{"field":{"p":{"var":{"x":"m"}},"f":"x"}}}}}}}}}}}}}}}},"line":6}]}"#

/-- tests/corpus/accept/A-leak-ref-box.w -/
meta def A_leak_ref_box : String := r#"{"effects":[{"name":"Panic","ops":[{"kind":"raise","name":"panic","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Fatal","ops":[{"kind":"terminal","name":"fatal","params":[{"name":"m","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Process","ops":[{"kind":"terminal","name":"abort","params":[],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Throw","ops":[{"kind":"raise","name":"throw","params":[{"name":"e","ty":"str"}],"ret":"never","line":0,"keeps":[]}],"line":0},{"name":"Signal","ops":[{"kind":"tail","name":"store","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Stderr","ops":[{"kind":"tail","name":"write","params":[{"name":"m","ty":"str"}],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Free","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0},{"name":"Alloc","ops":[{"kind":"tail","name":"free","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"fallible","name":"alloc","params":[],"ret":"unit","line":0,"keeps":[]},{"kind":"tail","name":"resize","params":[],"ret":"unit","line":0,"keeps":[]}],"line":0}],"structs":[{"name":"P","destr":"forget","copy":false,"fields":[{"name":"x","ty":"int","line":5}],"drop":null,"dropCaps":[],"dropLine":0,"line":5}],"enums":[],"handlers":[{"name":"PanicIsFatal","caps":[{"name":"f","effect":"Fatal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"f","op":"fatal","args":[{"read":{"line":0,"p":{"var":{"x":"m"}}}}]}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0},{"name":"RtFailsafe","caps":[{"name":"a","effect":"Signal","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0},{"name":"p","effect":"Process","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":0}],"fields":[],"mutFields":[],"effect":"Panic","shared":false,"clauses":[{"kind":"terminal","op":"panic","params":[{"name":"m","ty":"str"}],"cont":null,"body":{"seq":{"line":0,"a":{"perform":{"line":0,"c":"a","op":"store","args":[{"str":{"line":0,"s":"fault"}}]}},"b":{"seq":{"line":0,"a":{"unit":{"line":0}},"b":{"perform":{"line":0,"c":"p","op":"abort","args":[]}}}}}},"line":0}],"finallyCap":null,"finBody":null,"finLine":0,"line":0}],"fns":[{"name":"main","isPub":false,"tparams":[],"caps":[{"name":"al","effect":"Alloc","bound":{"kinds":[],"attrs":[],"optIn":null,"row":null,"line":null},"line":6}],"regions":[],"params":[],"ret":"int","retLine":0,"body":{"let_":{"line":7,"x":"a","ty":null,"e":{"arena":{"line":7,"c":"al"}},"body":{"let_":{"line":8,"x":"r","ty":null,"e":{"activate":{"line":8,"o":"a","body":{"seq":{"line":8,"a":{"unit":{"line":8}},"b":{"allocRef":{"line":8,"leak":true,"o":{"var":{"x":"a"}},"e":{"new":{"line":8,"c":"a.alloc","e":{"fieldLit":{"line":8,"name":"P","fields":[["x",8]],"args":[{"int":{"line":8,"n":1}}]}}}}}}}}}},"body":{"seq":{"line":9,"a":{"unit":{"line":9}},"b":{"read":{"line":9,"p":{"field":{"p":{"var":{"x":"r"}},"f":"x"}}}}}}}}}},"line":6}]}"#

-- A `Ref` read after its region's release; a release with a box of the region owned; an
-- allocation through a released region's capability; `o.alloc` outside `with o { … }`.
#guard runJ R_owner_destroyed_ref == some "violation region-liveness"
#guard runJ R_arena_stores_box == some "violation region-liveness"
#guard runJ R_owner_cap_arg_destroyed == some "violation region-liveness"
#guard runJ R_alloc_outside_activation == some "violation ambient"
-- An aborting guard outside the activation; a moved owner released at its new local's `let`,
-- its backing run once for its first chunk (decision 3781); `leak_ref` of a box gives it up, so
-- the release finds nothing live.
#guard runJ A_owner_guard_run_restores_active 1000000 == some "value 2"
#guard visitsJ A_owner_guard_run_restores_active == some [("backing", 8), ("release", 7), ("backing", 7)]
#guard runJ A_owner_moved 1000000 == some "value 3"
#guard visitsJ A_owner_moved == some [("backing", 8), ("release", 9), ("backing", 9)]
#guard runJ A_leak_ref_box 1000000 == some "value 1"

end KW.SemanticsTest
