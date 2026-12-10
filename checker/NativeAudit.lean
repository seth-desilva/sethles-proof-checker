/-
The axioms a checked proof rests on, from its export (lean4export NDJSON, written in the sandbox;
read here with the toolchain's own parser, as `lake comparator` reads it).

  lean --run checker/NativeAudit.lean EXPORT THEOREM...

Walks everything the theorems use, as comparator's axiom check does, and sorts each axiom met:

- one of Lean's three standard axioms: fine;
- a `native_decide` axiom: named `…._native.native_decide.ax_…` and stating exactly
  `@Eq Bool (@Decidable.decide p inst) true` with `p` closed, which is what `native_decide` adds
  (Lean.Meta.nativeEqTrue) once compiled code evaluated `decide p` to `true`;
- anything else: not allowed.

Prints one JSON object, {"native": N, "standard": [...], "bad": [...]}, and exits 0 if nothing is
bad. Whether the kernel accepts the export is checked separately (leanchecker --from-export).
-/
import LeanExport.Parse
import Lake.Check.Util
import Lean.Data.Json

open Lean

def standard : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- `…._native.native_decide.ax_…`: the name `native_decide` gives its axioms. -/
def nativeName (n : Name) : Bool :=
  match n with
  | .str (.str (.str _ "_native") "native_decide") s => s.startsWith "ax_"
  | _ => false

/-- `@Eq.{1} Bool (@Decidable.decide p inst) Bool.true`, with nothing loose. -/
def nativeShape (t : Expr) : Bool :=
  match t with
  | .app (.app (.app (.const ``Eq [.succ .zero]) (.const ``Bool [])) e) (.const ``Bool.true []) =>
    !e.hasLooseBVars && !e.hasFVar && !e.hasMVar &&
      (match e.getAppFn, e.getAppNumArgs with
       | .const ``Decidable.decide _, 2 => true
       | _, _ => false)
  | _ => false

partial def walk (env : LeanExport.ExportedEnv) (todo : Array Name) (seen : Std.HashSet Name)
    (axioms : Array Name) (missing : Array Name) : Array Name × Array Name :=
  if todo.isEmpty then (axioms, missing) else
  let n := todo.back!
  let todo := todo.pop
  if seen.contains n then walk env todo seen axioms missing else
  let seen := seen.insert n
  match env.constMap[n]? with
  | none => walk env todo seen axioms (missing.push n)
  | some info =>
    let axioms := if info matches .axiomInfo .. then axioms.push n else axioms
    let used : Array Name :=
      ((Lake.Check.runForUsedConsts (m := StateM (Array Name)) info fun x => modify (·.push x)).run #[]).2
    walk env (todo ++ used) seen axioms missing

def jsonNames (ns : Array Name) : Json := .arr (ns.map (Json.str ∘ toString))

def main (args : List String) : IO UInt32 := do
  let path :: theorems := args | do
    IO.eprintln "usage: NativeAudit EXPORT THEOREM..."
    return 2
  let env ← IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)
  let roots := theorems.toArray.map String.toName
  let (axioms, missing) := walk env roots {} #[] #[]
  let mut native : Nat := 0
  let mut std := #[]
  let mut bad : Array Json := #[]
  for m in missing do
    bad := bad.push (Json.mkObj [("name", toString m), ("why", "not in the export")])
  for a in axioms.qsort (·.lt ·) do
    if standard.contains a then
      std := std.push a
    else
      let some info := env.constMap[a]? | continue
      if nativeName a && nativeShape info.type then
        native := native + 1
      else
        let why := if nativeName a then "named like a native_decide axiom, but doesn't state `decide p = true`"
          else "not a standard axiom or a native_decide axiom"
        bad := bad.push (Json.mkObj [("name", toString a), ("why", why)])
  IO.println <| Json.compress <| Json.mkObj
    [("native", toJson native), ("standard", jsonNames std), ("bad", .arr bad)]
  return if bad.isEmpty then 0 else 1
