/-
`kw`: reads a Kernel W program as JSON (`weir kernel file.w`) on stdin and prints the model's
verdict and run, in the categories of the corpus harness (tests/corpus.rs):

  check: ok                    or one `check: <Rule> @<line>` per diagnostic (sorted, deduplicated)
  run: <category>              `outcome value <shown>`, `outcome unwind "<m>"`, `outcome halt "<m>"`,
                               `violation <monitor>`, `inconclusive`, `ill-formed`; `rejected` when
                               the check rejects and `--unchecked` is not given
  at: @<line> <detail>         after a violation or ill-formed run: where and why
  proof <level>: <verdict>     one line per `proofLevels` entry: the proved checker `check₂`
                               (KW/W2.lean) under the certificate `W2.certify` builds from
                               `KW.check`'s bounds: `outside` for a program outside the level's
                               fragment, else `accepts` (then the level's soundness theorem says no
                               path is stuck) or `rejects`
  walk: ok                     for a program the check accepts: every release of a region and
  walk: unvisited <kind>@<line>  every run of a backing an explored path made (`Exploration.visits`,
                               research/s6-kernel-regions.md §2.4) is a (kind, line) pair
                               `KW.Check.walkVisits` visits; else one line per pair it misses
  excl: <report>               with `--excl-inv`: the default path checked before every step by
                               each reading of `ExclInv` in `KW.ExclRun.Reading.all`, then
                               frozen-referent's and `noalias`'s first noted hits, each `<name> ok`
                               or `<name> <step>@<line>` (docs/research/per-borrow-tags.md §5)
  excl-gate: <report>          with `--excl-inv`, last: the same for the readings that gate
                               (`Reading.gates`: `use-shared`, `use-excl`), which
                               `just model-diff` and `just model-matrices-diff` fail an accepted
                               program on; the test switch `KW_EXCL_PLANT=<name>` fails that
                               reading at step 0

The run is the first violation or ill-formed path of `explore`, else the default path's result.
Fuel per path is 1000000 when the check accepts, 10000 otherwise (as tests/corpus.rs).

With `--certify`, `kw` prints one line instead and runs nothing: `certified: <fragment> (<theorem>)`
when `KW.Certify.certify` accepts the program (so `KW.Soundness.certify_sound` says no path is
stuck, whatever `KW.check` says), else `not certified: <first reason>`; exit 1 when not certified.
Exit 0, or 2 when the input does not decode or `KW_EXCL_PLANT` names no reading.
-/
module

public import KW.W4
public import KW.WR
public import KW.ExclRun
public import KW.Certify

@[expose] public section

open KW Lean

/-- Fuel per path, as the corpus harness runs a case: `Limits::default()` for an accepted
program, the reduced limit for the unchecked run of a rejected one. -/
def acceptedFuel : Nat := 1000000
def rejectedFuel : Nat := 10000
def maxPaths : Nat := 1024

def category : RunResult → String
  | .outcome (.value s) _ => s!"outcome value {s}"
  | .outcome (.unwind m) _ => s!"outcome unwind {m.quote}"
  | .outcome (.halt m) _ => s!"outcome halt {m.quote}"
  | .violation m _ _ => s!"violation {m.name}"
  | .inconclusive => "inconclusive"
  | .illFormed _ => "ill-formed"

/-- The run the corpus harness judges: a stuck path anywhere wins over the default path. -/
def judgedRun (p : Program) (fuel : Nat) (ex : Exploration) : RunResult :=
  match ex.stopped with
  | some (_, r) => r
  | none => (runPathW p fuel []).1

/-- The walk record's pairs `KW.check` does not visit, by line. -/
def unvisited (p : Program) (ex : Exploration) : List (String × Nat) :=
  let seen := Check.walkVisits p
  let missed := ex.visits.flatten.eraseDups.filter (!seen.contains ·)
  (missed.toArray.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 < b.1)).toList

def diagLines (ds : List Diag) : List String :=
  let keys := (ds.map fun d => (d.line, d.rule)).toArray.qsort
    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  keys.toList.eraseDups.map fun (l, r) => s!"check: {r} @{l}"

/-- The levels `check₂` is judged on, by fragment: W₂ (`KW.Soundness.w2_sound`), W₃
(`w3_sound`), W₄ syntax (`w4_sound` covers its sub-fragment `W4.inW4`) and WR (W₂'s shape with
fields, heap boxes and arena owners, whose soundness `KW.Soundness.WRSound` is stated, not proved). -/
def proofLevels : List (String × (Program → Bool)) :=
  [("W₂", W2.inW2), ("W₃", W3.inW3), ("W₄", W4.inW4k), ("WR", WR.inWR)]

/-- `check₂`'s verdict per level under the certificate built from `KW.check`'s inferred bounds
(`KW.Certify.cert`); `outside` off the level's fragment. The verdict does not depend on the level:
it runs once. -/
def proofVerdicts (p : Program) : List (String × String) :=
  let ok : Thunk Bool := Thunk.mk fun _ => W2.check₂ p (Certify.cert p)
  proofLevels.map fun (l, inFrag) =>
    (l, if !inFrag p then "outside" else if ok.get then "accepts" else "rejects")

def main (args : List String) : IO UInt32 := do
  let unchecked := args.contains "--unchecked"
  let planted := (← IO.getEnv "KW_EXCL_PLANT").getD ""
  let plant := ExclRun.Reading.all.find? (·.name == planted)
  if planted != "" && plant.isNone then
    IO.eprintln s!"kw: KW_EXCL_PLANT={planted} names no reading of KW.ExclRun.Reading.all"
    return 2
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= fromJson? (α := Program) with
  | .error e =>
    IO.eprintln s!"kw: cannot decode the program: {e}"
    pure 2
  | .ok p =>
    if args.contains "--certify" then
      IO.println (Certify.report p)
      return if Certify.certify p then 0 else 1
    let ds := check p
    if ds.isEmpty then IO.println "check: ok"
    for (l, v) in proofVerdicts p do IO.println s!"proof {l}: {v}"
    for l in diagLines ds do IO.println l
    if !ds.isEmpty && !unchecked then
      IO.println "run: rejected"
    else
      let fuel := if ds.isEmpty then acceptedFuel else rejectedFuel
      let ex := explore p fuel maxPaths
      let r := judgedRun p fuel ex
      IO.println s!"run: {category r}"
      match r with
      | .violation _ detail line => IO.println s!"at: @{line} {detail}"
      | .illFormed what => IO.println s!"at: {what}"
      | _ => pure ()
      if ds.isEmpty then
        match unvisited p ex with
        | [] => IO.println "walk: ok"
        | ms => for (k, l) in ms do IO.println s!"walk: unvisited {k}@{l}"
      if args.contains "--excl-inv" then
        for l in ExclRun.report p fuel plant do IO.println l
    pure 0
