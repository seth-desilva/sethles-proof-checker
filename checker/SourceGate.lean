/-
Whether a proof's `native_decide` checks can be trusted to the compiler, from its source alone.

  lean --run checker/SourceGate.lean SPEC

`native_decide` runs `decide p` as compiled code and, if that says `true`, adds an axiom saying so.
Such an axiom is a plain statement: nothing about it shows where it came from, or that the code that
ran is the code `p` is about. Lean gives a file several ways to break either link: declare the axiom
itself, directly or from a metaprogram; give a function other compiled code than its definition
(`implemented_by`, `extern`, `export`, `unsafe`, a `csimp` lemma that is only assumed); or run code
while it builds. The kernel sees none of that.

So the upload may only use what can do none of it. This reads each of its files with Lean's own
parser, before anything uploaded has run, and lets through:

- commands on a list (definitions, theorems, namespaces, …), never an axiom, `unsafe` or `meta`;
- attributes and options on a list;
- `notation`, and macros that are nothing but a quotation: what they expand to is all in view;
- no term or tactic that runs code given to it (`run_tac`, `by_elab`, …), and no name from Lean's own
  metaprogramming (`Lean.addDecl`, `MetaM`, …), so nothing it defines could act on a build anyway.

A command, attribute or option not on its list is refused, whatever it is, so one this has never heard
of doesn't pass. Terms and tactics are too many to list: the refused ones are those that evaluate what
they are given in the pinned Lean and Mathlib, to be looked over again when either changes.
Reading with Lean's parser, in the environment each file is built in, means comments, strings and odd
names can't hide anything: this sees what Lean will see. A file that can't be followed is refused too.

SPEC is JSON: {"modules": [{"module": "A.B", "path": "…/A/B.lean"}, …]}, the upload's modules. The
answer is the last line of the output: {"ok": true}, or {"ok": false, "module": …, "line": …,
"why": …}. LEAN_PATH must hold the site library, and Mathlib if the upload uses it.
-/
import Lean

open Lean Parser Elab

namespace SourceGate

/-! ## The lists -/

/-- Commands the upload may use. What is inside them is looked at too. -/
def allowedCommands : NameSet := .ofList [
  ``Command.declaration, ``Command.namespace, ``Command.section, ``Command.end, ``Command.open,
  ``Command.export, ``Command.variable, ``Command.universe, ``Command.set_option, ``Command.attribute,
  ``Command.mutual, ``Command.deriving, ``Command.moduleDoc, ``Command.in, ``Command.include,
  ``Command.omit, ``Command.addDocString, ``Command.classAbbrev, ``Command.eoi,
  ``Command.check, ``Command.check_failure, ``Command.print, ``Command.printSig,
  ``Command.printAxioms, ``Command.printEqns, ``Command.synth, ``Command.guardCmd,
  ``Command.guardExprCmd, ``Lean.reduceCmd, ``Lean.guardMsgsCmd,
  ``Lean.Parser.commandSeal__, ``Lean.Parser.commandUnseal__,
  -- Mathlib's and Batteries' own.
  `lemma, `Batteries.Tactic.Alias.alias, `Batteries.Tactic.Alias.aliasLR]

/-- Commands that add syntax. Allowed under `checkSyntaxCommand`'s conditions. -/
def syntaxCommands : NameSet := .ofList [
  ``Command.notation, ``Command.mixfix, ``Command.macro, ``Command.macro_rules, ``Command.syntax]

/-- Commands that change what later ones mean, and so are run here too. -/
def scopeCommands : NameSet := .ofList [
  ``Command.namespace, ``Command.section, ``Command.end, ``Command.open, ``Command.export,
  ``Command.set_option]

/-- Attributes the upload may use: none runs its code, or changes what a definition compiles to. -/
def allowedAttributes : Std.HashSet String := .ofList [
  "simp", "ext", "congr", "refl", "symm", "trans", "grind", "grind!", "grind?", "norm_cast",
  "push_cast", "inline", "noinline", "always_inline", "macro_inline", "inline_if_reduce",
  "specialize", "nospecialize", "reducible", "irreducible", "semireducible", "instance_reducible",
  "implicit_reducible", "instance", "default_instance", "class", "match_pattern", "elab_as_elim",
  "elab_without_expected_type", "induction_eliminator", "cases_eliminator", "coe", "deprecated",
  "inherit_doc", "expose", "no_expose", "pp_nodot", "pp_using_anonymous_constructor", "seval",
  "bv_normalize", "never_extract", "unbox", "wf_preprocess",
  -- Mathlib's and Batteries' own.
  "simps", "simps!", "to_additive", "gcongr", "mono", "fun_prop", "continuity", "measurability",
  "aesop", "reassoc", "elementwise", "to_app", "to_dual", "push", "algebraize", "functor_norm",
  "monad_norm", "nolint", "ring_nf", "field_simps", "zify_simps", "qify_simps", "rify_simps",
  "mfld_simps", "parity_simps", "bound", "nontriviality", "stacks", "kerodon", "wikidata"]

/-- Options the upload may set, by their first part. Not `compiler`, `debug`, `interpreter`, … -/
def allowedOptions : Std.HashSet String := .ofList [
  "maxHeartbeats", "maxRecDepth", "maxSynthPendingDepth", "synthInstance", "autoImplicit",
  "relaxedAutoImplicit", "exponentiation", "linter", "pp", "trace", "profiler", "diagnostics",
  "warn", "warningAsError", "grind", "backward", "tactic", "aesop", "says", "simprocs", "guard_msgs",
  "quotPrecheck", "hygiene", "structureDiamondWarning", "allowUnsafeReducibility"]

/-- Syntax that runs the code it is given, or gives a definition other code. -/
def refusedKinds : Std.HashMap Name String := .ofList [
  (``Command.axiom, "declares an axiom"),
  (``Command.unsafe, "uses `unsafe`"),
  (``Term.unsafe, "uses `unsafe`"),
  (``Command.meta, "declares `meta` code"),
  (``Lean.byElab, "runs a metaprogram (`by_elab`)"),
  (`Lean.runTac, "runs a metaprogram (`run_tac`)"),
  (`Lean.Parser.Tactic.runTac, "runs a metaprogram (`run_tac`)"),
  (`Mathlib.Meta.eval_expr, "runs code while it builds (`eval%`)")]

/-- The same, by keyword, whatever syntax it is part of. -/
def refusedTokens : Std.HashSet String := .ofList [
  "axiom", "unsafe", "meta", "by_elab", "by_elabq", "run_tac", "run_tacq", "run_conv", "run_cmd",
  "run_elab", "run_meta", "eval%", "idbg", "with_panel_widgets", "plausible", "slim_check"]

/-- Where Lean's and the libraries' own syntax is named: the upload's may not look like it. -/
def trustedRoots : Std.HashSet Name := .ofList [
  `Lean, `Lake, `Init, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `Knights]

/-! ## The state of a file being read -/

structure State where
  cmd : Command.State
  /-- The names the upload has declared so far, here and in the modules it imports. -/
  declared : Array Name := #[]
  /-- Whether a constant belongs to Lean's metaprogramming, once worked out. -/
  isMeta : Std.HashMap Name Bool := {}

structure Context where
  file : String
  fileMap : FileMap
  /-- Another module of the upload imports this one, so its syntax reaches that one too. -/
  imported : Bool
  /-- What the file starts from, without anything the upload declares. -/
  base : Environment

structure Refusal where
  pos? : Option String.Pos.Raw
  why : String

abbrev M := ReaderT Context <| StateT State <| ExceptT Refusal IO

def refuse {α} (stx : Syntax) (why : String) : M α :=
  throw { pos? := stx.getPos?, why }

def scope : M Command.Scope := return (← get).cmd.scopes.head!
def env : M Environment := return (← get).cmd.env

/-- Run a command's own elaborator (Lean's), here only for its effect on what follows. -/
def elaborate (stx : Syntax) : M Unit := do
  let ctx ← read
  let state := { (← get).cmd with messages := {} }
  let run := (Command.elabCommand stx).run
    { fileName := ctx.file, fileMap := ctx.fileMap, snap? := none, cancelTk? := none }
  match ← (run.run state).toIO' with
  | .error e => refuse stx s!"couldn't be followed ({← e.toMessageData.toString})"
  | .ok (_, after) =>
    if after.messages.hasErrors then
      let said ← (after.messages.toList.filter (·.severity matches .error)).mapM (·.data.toString)
      refuse stx s!"couldn't be followed ({said.headD ""})"
    modify fun s => { s with cmd := { after with messages := {}, infoState := {} } }

/--
Run a command that adds syntax. Its names needn't all be known here: not every name the upload
declares is (`declare`), and Lean checks them when it builds the file.
-/
def elaborateSyntax (stx : Syntax) : M Unit := do
  let before := (← get).cmd.scopes
  let quiet (s : Command.Scope) := { s with opts := s.opts.set `quotPrecheck false }
  modify fun s => { s with cmd := { s.cmd with scopes := before.modifyHead quiet } }
  elaborate stx
  modify fun s => { s with cmd := { s.cmd with scopes := before } }

/-- Make a name the upload declares known, so that names resolve here as when it is built. -/
def declare (name : Name) : M Unit := do
  let e ← env
  if name.isAnonymous || e.contains name then return
  let decl := Declaration.axiomDecl
    { name, levelParams := [], type := .const ``True [], isUnsafe := false }
  let .ok e := e.addDeclCore 0 1000 decl none | return
  let mut e := e
  let mut path := Name.anonymous
  for part in name.components do
    path := path ++ part
    e := e.registerNamespace path
  modify fun s => { s with
    cmd := { s.cmd with env := e }
    declared := s.declared.push name }

/-! ## The checks -/

/-- What a constant's type rests on: the constants in it, and for a type, those it is made of. -/
def restsOn (e : Environment) (c : Name) : Array Name :=
  match e.find? c with
  | some (.inductInfo t) => t.type.getUsedConstants ++ t.ctors.toArray
  | some info =>
    let isType := info.type.getForallBody.isSort
    let value := if isType then info.value?.elim #[] (·.getUsedConstants) else #[]
    info.type.getUsedConstants ++ value
  | none => #[]

/--
Is `c` part of metaprogramming: from Lean's own modules (its data structures aside), or with a type
that comes down to something that is, however many definitions of Mathlib's lie between?
-/
def isMeta (c : Name) : M Bool := do
  let e := (← read).base
  let fromLean (n : Name) : Bool := match e.getModuleIdxFor? n with
    | some i =>
      let m := e.header.moduleNames[i.toNat]!
      (m.getRoot == `Lean || m.getRoot == `Lake) && !(`Lean.Data).isPrefixOf m
    | none => false
  let known := (← get).isMeta
  let mut found := false
  let mut seen : NameSet := {}
  let mut todo := #[c]
  while !found && !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    match known[n]? with
    | some b => found := b
    | none =>
      seen := seen.insert n
      if fromLean n then found := true else todo := todo ++ restsOn e n
  -- Nothing met on the way is part of it either, if `c` isn't.
  let met := if found then #[c] else seen.toArray
  modify fun s => { s with isMeta := met.foldl (init := s.isMeta) (·.insert · found) }
  return found

/-- The name of an attribute as written: `simp` in `@[simp ↓]`, `foo` in `@[local foo bar]`. -/
partial def attributeName (attr : Syntax) : Option String :=
  match attr with
  | .ident _ _ n _ => some n.eraseMacroScopes.toString
  | .atom _ s => some s.trimAscii.toString
  | .node _ _ args => if attr.isAntiquots then none else args.findSome? attributeName
  | .missing => none

/--
The parser passes over an `open` it can't resolve, and Lean may not: they must agree. So every
namespace opened must be one this knows, each looked up with the ones before it open, as Lean does.
-/
def checkOpen (stx : Syntax) : M Unit := do
  let s ← scope
  let simple := stx.isOfKind ``Command.openSimple
  let opened :=
    if simple then stx[0].getArgs
    else if stx.isOfKind ``Command.openScoped then stx[1].getArgs
    else if stx.isOfKind ``Command.openHiding || stx.isOfKind ``Command.openOnly
      || stx.isOfKind ``Command.openRenaming then #[stx[0]]
    else #[]
  let mut openDecls := s.openDecls
  for ns in opened do
    let found := ResolveName.resolveNamespace (← env) s.currNamespace openDecls ns.getId
    if found.isEmpty then refuse stx s!"opens `{ns.getId}`, a namespace the checker can't find"
    if simple then openDecls := found.map (.simple · []) ++ openDecls

/-- The syntax there is, by what matters here: every command and every attribute. -/
structure Kinds where
  commands : NameSet
  attributes : NameSet

def Kinds.of (e : Environment) : Kinds :=
  let kinds (category : Name) := match (parserExtension.getState e).categories.find? category with
    | some c => c.kinds.foldl (init := {}) fun s k _ => s.insert k
    | none => {}
  { commands := kinds `command, attributes := kinds `attr }

/-- Look at a piece of syntax and everything in it. `quoted`: inside a macro's quotation. -/
partial def check (kinds : Kinds) (stx : Syntax) (quoted := false) : M Unit := do
  match stx with
  | .missing => refuse stx "couldn't be read"
  | .atom _ s =>
    if refusedTokens.contains s.trimAscii.toString then refuse stx s!"uses `{s.trimAscii}`"
  | .ident _ _ n _ =>
    -- With what the upload declares (an `export` gives a name another), and as if it declared nothing:
    -- a name of its own can look as if it were meant and not be (`protected`, or another file's
    -- `private`).
    let s ← scope
    for e in [← env, (← read).base] do
      for (c, _) in ResolveName.resolveGlobalName e s.opts s.currNamespace s.openDecls
          n.eraseMacroScopes do
        if ← isMeta c then refuse stx s!"uses `{c}`, part of Lean's metaprogramming"
  | .node _ kind args =>
    if let some why := refusedKinds[kind]? then refuse stx why
    if stx.isQuot then refuse stx "builds syntax (a quotation outside a simple macro)"
    if quoted && stx.isAntiquot then
      unless stx.getAntiquotTerm.isIdent || stx.getAntiquotTerm.isOfKind ``Term.hole do
        refuse stx "has a macro that computes what it expands to"
      return
    if kinds.commands.contains kind && !allowedCommands.contains kind then
      refuse stx (match stx.getHead? with
        | some (.atom _ s) => s!"uses the command `{s.trimAscii}`, which isn't on the checker's list"
        | _ => s!"uses a command that isn't on the checker's list ({kind})")
    let isAttr := kinds.attributes.contains kind
    if isAttr || kind == ``Term.attrInstance then
      match attributeName (if isAttr then stx else stx[1]) with
      | some a =>
        unless allowedAttributes.contains a do
          refuse stx s!"uses the attribute `{a}`, which isn't on the checker's list"
      | none => refuse stx "has an attribute whose name can't be read"
    if kind == ``Command.set_option || kind == ``Term.set_option || kind == ``Tactic.set_option
        || args[0]?.any (·.isToken "set_option") then
      let some (.ident _ _ o _) := args.find? (·.isIdent) | refuse stx "sets an option that can't be read"
      unless allowedOptions.contains o.eraseMacroScopes.getRoot.toString do
        refuse stx s!"sets the option `{o}`, which isn't on the checker's list"
    checkOpen stx
    -- Aesop has a phase called `unsafe`, which has nothing to do with unsafe code.
    let args := if (`Aesop).isPrefixOf kind then args.filter (!·.isToken "unsafe") else args
    for a in args do check kinds a quoted

/-- A macro's right-hand side: one quotation, filled in only with the macro's own arguments. -/
def checkQuotation (kinds : Kinds) (rhs : Syntax) : M Unit := do
  unless rhs.isQuot do refuse rhs "has a macro that isn't just a quotation"
  for a in rhs.getArgs do check kinds a (quoted := true)

/--
A command that adds syntax. It is run here as well, so that what follows is read as Lean will read
it. Only in a file no other uploaded file imports, unless it is `local`: its reach is then this file.
-/
def checkSyntaxCommand (kinds : Kinds) (stx : Syntax) : M Unit := do
  let some kindAt := stx.getArgs.findIdx? (·.isOfKind ``Term.attrKind) | refuse stx "couldn't be read"
  let isLocal := (stx[kindAt].find? (·.isToken "local")).isSome
  if (← read).imported && !isLocal then
    refuse stx "adds syntax that other files of the upload see (make it `local`)"
  if (stx.find? (·.isOfKind ``Command.namedName)).isSome
      || trustedRoots.contains (← scope).currNamespace.getRoot then
    refuse stx "names its own syntax"
  if stx.isOfKind ``Command.macro then
    let tail := stx[stx.getNumArgs - 1]
    let rhs := tail[tail.getNumArgs - 1]
    for a in stx.getArgs.pop do check kinds a
    checkQuotation kinds (if rhs.isOfKind ``Command.macroRhs then rhs[0] else rhs)
  else if stx.isOfKind ``Command.macro_rules then
    for a in stx.getArgs.pop do check kinds a
    for alt in stx[stx.getNumArgs - 1][0].getArgs do
      unless alt.isOfKind ``Term.matchAlt do refuse alt "has a macro that can't be read"
      for pats in alt[1].getSepArgs do
        for pat in pats.getSepArgs do checkQuotation kinds pat
      checkQuotation kinds alt[3]
  else
    for a in stx.getArgs do check kinds a
  elaborateSyntax stx

/-- The names a command declares, as written: definitions, constructors and fields. -/
partial def declaredNames (stx : Syntax) (parent : Name := .anonymous) : Array Name := Id.run do
  let mut parent := parent
  let mut out := #[]
  for a in stx.getArgs do
    if a.isOfKind ``Command.declId then
      parent := a[0].getId
      out := out.push parent
    else if a.isOfKind ``Command.ctor || a.isOfKind ``Command.structSimpleBinder
        || a.isOfKind ``Command.structExplicitBinder then
      for x in a.getArgs do
        for i in (if x.isIdent then #[x] else x.getArgs) do
          if i.isIdent && !parent.isAnonymous then out := out.push (parent ++ i.getId)
    else out := out ++ declaredNames a parent
  return out

/-- Read a file's commands in order, from `pos`, in the state left by its header. -/
partial def readFile (ictx : InputContext) (pstate : ModuleParserState) : M Unit := do
  let s ← scope
  let (stx, pstate, messages) := parseCommand ictx
    { env := ← env, options := s.opts, currNamespace := s.currNamespace, openDecls := s.openDecls }
    pstate {}
  if messages.hasErrors then
    let map := (← read).fileMap
    let error := messages.toList.find? (·.severity matches .error)
    throw {
      pos? := (error.map (map.ofPosition ·.pos)).orElse fun _ => stx.getPos?
      why := "couldn't be read by Lean's parser" }
  if stx.isOfKind ``Command.eoi then return
  let kinds := Kinds.of (← env)
  if syntaxCommands.contains stx.getKind then checkSyntaxCommand kinds stx
  else
    -- Its own names first: they are known inside it (a definition may be recursive).
    let ns := (← scope).currNamespace
    for n in declaredNames stx do
      declare (if n.getRoot == `_root_ then n.replacePrefix `_root_ .anonymous else ns ++ n)
    check kinds stx
    if scopeCommands.contains stx.getKind then elaborate stx
  readFile ictx pstate

end SourceGate

open SourceGate

structure Source where
  module : Name
  path : String
  imports : Array Import := #[]

/-- The modules in an order where each comes after those it imports. -/
partial def inOrder (byName : NameMap (Source × α)) (m : Name) (done : Array Name × NameSet) :
    Array Name × NameSet :=
  let (order, seen) := done
  match byName.find? m with
  | some (s, _) =>
    if seen.contains m then done else
    let (order, seen) := s.imports.foldl (init := (order, seen.insert m)) fun done i =>
      inOrder byName i.module done
    (order.push m, seen)
  | none => done

def answer (fields : List (String × Json)) : IO UInt32 := do
  IO.println (Json.mkObj fields).compress
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  let [spec] := args | do
    IO.eprintln "usage: SourceGate SPEC"
    return 2
  -- Mathlib's syntax is set up by its own initializers; the upload's modules are never imported.
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let spec ← IO.ofExcept (Json.parse (← IO.FS.readFile spec))
  let modules ← IO.ofExcept (spec.getObjVal? "modules" >>= Json.getArr?)
  let sources ← modules.mapM fun m => IO.ofExcept do
    return { module := (← m.getObjValAs? String "module").toName, path := ← m.getObjValAs? String "path" : Source }
  let refused (s : Source) (line : Nat) (why : String) :=
    answer [("ok", false), ("module", toString s.module), ("line", line), ("why", why)]

  -- The headers: what each module imports, from the upload and from outside it.
  let mut byName : NameMap (Source × InputContext × ModuleParserState) := {}
  for s in sources do
    let ictx := mkInputContext (← IO.FS.readFile s.path) s.path
    let (header, pstate, messages) ← parseHeader ictx
    if messages.hasErrors then return ← refused s 1 "its imports couldn't be read by Lean's parser"
    -- A `module` file passes on only some of what it imports, which this doesn't follow.
    if HeaderSyntax.isModule header then return ← refused s 1 "uses Lean's module system (`module`)"
    byName := byName.insert s.module ({ s with imports := headerToImports header }, ictx, pstate)
  let mut imported : NameSet := {}
  for (_, s, _) in byName do
    for i in s.imports do
      if byName.contains i.module then imported := imported.insert i.module

  let mut environments : Std.HashMap (Array Name) Environment := {}
  let mut declared : NameMap (Array Name) := {}
  let (order, _) := sources.foldl (init := (#[], {})) fun done s => inOrder byName s.module done
  for m in order do
    let some (s, ictx, pstate) := byName.find? m | continue
    -- Everything it imports, directly or through the upload's other modules.
    let mut outside : Array Import := #[]
    let mut uploaded : Array Name := #[]
    let mut todo := s.imports.toList
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let i := todo.head!
      todo := todo.tail!
      if seen.contains i.module then continue
      seen := seen.insert i.module
      match byName.find? i.module with
      | some (m, _) =>
        uploaded := uploaded.push i.module
        todo := m.imports.toList ++ todo
      | none => outside := outside.push { module := i.module }
    let key := outside.map (·.module)
    let base ← match environments[key]? with
      | some e => pure e
      | none => importModules outside {} (leakEnv := true) (loadExts := true)
    environments := environments.insert key base
    let ctx : SourceGate.Context :=
      { file := s.path, fileMap := ictx.fileMap, imported := imported.contains s.module, base }
    -- As `lake` builds it, but one thing at a time.
    let options := Elab.async.set {} false
    let state : SourceGate.State :=
      { cmd := Command.mkState (base.setMainModule s.module) {} options }
    let act : SourceGate.M Unit := do
      for m in uploaded do
        for n in declared.getD m #[] do declare n
      modify fun st => { st with declared := #[] }
      readFile ictx pstate
    match ← ((act.run ctx).run state).run with
    | .error r => return ← refused s (ictx.fileMap.toPosition (r.pos?.getD 0)).line r.why
    | .ok (_, st) => declared := declared.insert s.module st.declared
  answer [("ok", true)]
