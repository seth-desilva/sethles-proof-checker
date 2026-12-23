// What SourceGate.lean lets through, and what it refuses. Needs Lean (the
// toolchain in lean-toolchain) on PATH, and nothing else:
//
//   node --test checker/*.test.mjs
import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, describe, it } from 'node:test';
import { promisify } from 'node:util';
import { GATE, readAnswer, readModules } from './gate.mjs';

const run = promisify(execFile);
const dir = mkdtempSync(join(tmpdir(), 'gate-'));
after(() => rmSync(dir, { recursive: true }));

let count = 0;
/** The answer for an upload of these files: { Module: text }. */
async function gate(files) {
	const id = count++;
	const modules = Object.entries(files).map(([module, text]) => {
		const path = join(dir, `${id}-${module}.lean`);
		writeFileSync(path, text);
		return { module, path };
	});
	return readModules(modules, async (command, input) => {
		const spec = join(dir, `${id}.json`);
		writeFileSync(spec, JSON.stringify(input));
		const { stdout } = await run('lean', ['--run', GATE, command, spec]);
		return readAnswer(stdout);
	});
}

const passes = (name, files) =>
	it(name, async () => {
		const answer = await gate(typeof files === 'string' ? { Solution: files } : files);
		assert.equal(answer.ok, true, answer.why);
	});
const refuses = (name, files, why) =>
	it(name, async () => {
		const answer = await gate(typeof files === 'string' ? { Solution: files } : files);
		assert.equal(answer.ok, false, 'it was let through');
		assert.match(answer.why, why);
	});

describe('ordinary proofs pass', { concurrency: 4 }, () => {
	// Each set of imports is read by a process of its own; one that uses another's
	// definitions still knows their names (Tools.next), and `open` finds the namespace.
	passes('files that import different things', {
		Base: 'import Std.Data.HashSet\ndef base (n : Nat) : Nat := n + 1\n',
		Other: 'import Std.Data.HashMap\ndef other (n : Nat) : Nat := n + 2\n',
		Solution: 'import Base\nimport Other\ntheorem t : base 1 = other 0 := by native_decide\n'
	});
	passes('names from a file that imports something else', {
		Tools: 'import Std.Data.HashSet\nnamespace «My tools»\ndef next (n : Nat) : Nat := n + 1\nend «My tools»\n',
		Solution:
			'import Tools\nimport Std.Data.HashMap\nopen «My tools» (next)\ntheorem t : next 1 = 2 := by native_decide\n'
	});
	passes(
		'definitions, theorems, namespaces, options and the usual attributes',
		`import Std
/-! Says \`unsafe\`, run_tac, axiom and _native, which here is only text. -/
set_option maxRecDepth 4000
set_option autoImplicit false
open Std
namespace Search
/-- "elab" too. -/
structure Board where
  size : Nat
  marks : List (Int × Int) := []
  deriving DecidableEq, Repr
inductive Step | north | «far/-away» (n : Nat)
  deriving BEq
@[inline, simp] def Board.grow (b : Board) : Board := { b with size := b.size + 1 }
@[specialize] def message (n : Nat) : String := s!"by_elab {n + 1} -- text /-" ++ r"\\" ++ "x"
def quoteChar : Char := '"'
instance : Inhabited Board := ⟨⟨0, []⟩⟩
private def check (n : Nat) : Bool := go n 0 where
  go : Nat → Nat → Bool
    | 0, k => k % 2 == 0 || k % 2 == 1
    | n + 1, k => go n (k + 1)
theorem check_ok : check 1000 = true := by native_decide
end Search
open Search in
theorem used : (Board.grow ⟨1, []⟩).size = 2 := by simp
open Search (message)
mutual
def even' : Nat → Bool | 0 => true | n + 1 => odd' n
def odd' : Nat → Bool | 0 => false | n + 1 => even' n
end
attribute [local simp] Nat.add_comm in
theorem last (a b : Nat) : a + b = b + a := by simp
#print axioms Search.check_ok
`
	);
	passes(
		'notation, and macros that are only a quotation',
		`local notation "‖" n "‖" => Nat.succ n
infixl:65 " +++ " => Nat.add
local macro "finish" : tactic => \`(tactic| (simp <;> omega))
macro "close_with " t:term : tactic => \`(tactic| exact $t)
syntax "both " tactic : tactic
macro_rules | \`(tactic| both $t) => \`(tactic| (constructor <;> $t))
theorem a (n : Nat) : ‖n‖ = n + 1 := by finish
theorem b : 1 +++ 1 = 2 := by close_with rfl
theorem c : True ∧ True := by both trivial
`
	);
	// Main file first, as prepare.mjs finds them.
	passes('several files, with names and namespaces from one another', {
		Solution: `import Mid
open Tables Deep.Down
open Tables (Row)
theorem r : (Row.next ⟨x⟩).n = 2 := rfl
`,
		Mid: 'import Base\nnamespace Deep.Down\ndef x := 1\nend Deep.Down\n',
		Base: `namespace Tables
structure Row where
  n : Nat
def Row.next (r : Row) : Row := ⟨r.n + 1⟩
end Tables
`
	});
	passes(
		'a name of one’s own that Lean’s metaprogramming also has',
		`import Lean
namespace Mine
def Expr := Nat
def addDecl (e : Expr) : Nat := Nat.succ e
def two : Nat := addDecl (1 : Nat)
end Mine
`
	);
	passes('a main program, which nothing runs', 'def main : IO Unit := IO.println "hello"\n');
});

describe('axioms and other code than a definition’s own', { concurrency: 4 }, () => {
	refuses('an axiom', 'axiom a : 1 = 1\n', /declares an axiom|uses `axiom`/);
	refuses('an axiom after an attribute', '@[simp] private axiom a : 1 = 1\n', /axiom/);
	refuses('an unsafe definition', 'unsafe def f : Nat := 1\n', /unsafe/);
	refuses('an unsafe term', 'def f : Nat := unsafe 1\n', /unsafe/);
	refuses('implemented_by', 'def g := 1\n@[implemented_by g] def f := 1\n', /`implemented_by`/);
	refuses('extern', '@[extern "f"] def f (n : Nat) := n\n', /`extern`/);
	refuses('export', '@[export f] def f (n : Nat) := n\n', /`export`/);
	refuses('csimp', 'def f := 1\ndef g := 1\n@[csimp] theorem h : @f = @g := rfl\n', /`csimp`/);
	refuses(
		'csimp added later, among others',
		'def f := 1\ndef g := 1\ntheorem h : @f = @g := rfl\nattribute [simp, local csimp] h\n',
		/`csimp`/
	);
	refuses('init', '@[init] def f : IO Unit := pure ()\n', /`init`/);
	refuses('compiler options', 'set_option compiler.extract_closed false\n', /`compiler/);
	refuses('debug options, in a term', 'def f := set_option debug.x true in 1\n', /`debug/);
});

describe('code that runs while the file is built', { concurrency: 4 }, () => {
	const lean = 'import Lean\nopen Lean Elab Meta\n';
	refuses('#eval', '#eval 1\n', /`#eval`/);
	refuses('run_cmd', lean + 'run_cmd pure ()\n', /run_cmd/);
	refuses('initialize', lean + 'initialize pure ()\n', /`initialize`/);
	refuses('elab', lean + 'elab "x" : tactic => pure ()\n', /`elab`/);
	refuses('elab_rules', lean + 'syntax "x" : term\nelab_rules : term | `(x) => pure default\n', /`elab_rules`/);
	refuses('a simproc', 'simproc_decl f (_ + _) := fun _ => return .continue\n', /`simproc_decl`/);
	refuses('meta definitions', 'meta def f := 1\n', /meta/);
	refuses('run_tac', lean + 'theorem t : True := by\n  run_tac pure ()\n  trivial\n', /run_tac/);
	refuses('by_elab', lean + 'def f : Nat := by_elab return mkNatLit 1\n', /by_elab/);
	refuses('by_elab inside a string', lean + 'def f := s!"{(by_elab return mkNatLit 1 : Nat)}"\n', /by_elab/);
	refuses(
		'by_elab after a name that looks like a comment',
		lean + 'def «/-» := 1\ndef f : Nat := by_elab return mkNatLit 1\n-- -/\n',
		/by_elab/
	);
	refuses('a metaprogram nothing runs', lean + 'def f : MetaM Unit := pure ()\n', /`Lean.Meta.MetaM`/);
	refuses('Lean’s functions by full name', 'import Lean\ndef f := @Lean.addDecl\n', /`Lean.addDecl`/);
	refuses(
		'Lean’s functions under another name',
		'import Lean\nexport Lean (addDecl)\ndef f := @addDecl\n',
		/addDecl/
	);
	refuses(
		'Lean’s functions behind a protected name of one’s own',
		'import Lean\nopen Lean\nnamespace M\nprotected def addDecl := 1\ndef f := @addDecl\n',
		/`Lean.addDecl`/
	);
	refuses(
		'Lean’s functions behind another file’s private name',
		{
			Solution: 'import Base\nopen Lean\nnamespace M\ndef f := @addDecl\n',
			Base: 'import Lean\nnamespace M\nprivate def addDecl := 1\n'
		},
		/`Lean.addDecl`/
	);
	refuses('a quotation', lean + 'def f : MacroM Syntax := `(1 + 1)\n', /metaprogramming|quotation/);
});

describe('syntax that would hide something', { concurrency: 4 }, () => {
	refuses('a macro that computes', 'macro "x" : term => do return ← `(1)\n', /isn't just a quotation/);
	refuses(
		'a macro that fills in something computed',
		'macro "x" : term => `($(Lean.mkIdent `Nat.zero))\n',
		/computes what it expands to/
	);
	refuses('a macro for an axiom', 'macro "x" : command => `(axiom a : 1 = 1)\n', /axiom/);
	refuses(
		'a macro for an attribute given to it',
		'macro "mark " a:ident x:ident : command => `(attribute [$a:ident] $x)\n',
		/attribute whose name can't be read/
	);
	refuses(
		'an attribute as a macro’s argument',
		`syntax "mark " attr : tactic
macro_rules | \`(tactic| mark $_) => \`(tactic| skip)
theorem t : True := by
  mark csimp
  trivial
`,
		/`csimp`/
	);
	refuses('rules that compute', 'syntax "x" : term\nmacro_rules | `(x) => pure default\n', /isn't just/);
	refuses('syntax named like Lean’s', 'syntax (name := Lean.a) "x" : term\n', /names its own syntax/);
	refuses('syntax in Lean’s namespace', 'namespace Lean.X\nsyntax "x" : term\n', /names its own syntax/);
	refuses('a new kind of syntax', 'declare_syntax_cat x\n', /`declare_syntax_cat`/);
	refuses(
		'syntax other files see',
		{ Base: 'notation "‖" n "‖" => Nat.succ n\n', Solution: 'import Base\ndef f := 1\n' },
		/other files/
	);
});

describe('what can’t be followed is refused', { concurrency: 4 }, () => {
	refuses('a file that doesn’t parse', 'def f := (\n', /couldn't be read by Lean's parser/);
	refuses('an unknown namespace', 'open Nowhere in\ndef f := 1\n', /`Nowhere`/);
	refuses('a module file', 'module\npublic def f := 1\n', /module system/);
	refuses('a command cut short', 'def f := 1\n#exit\naxiom a : 1 = 1\n', /`#exit`/);
	refuses('something in an imported file', {
		Base: 'axiom a : 1 = 1\n',
		Solution: 'import Base\ntheorem t : 1 = 1 := a\n'
	}, /axiom/);
	it('says where', async () => {
		const answer = await gate({ Solution: 'def f := 1\n\naxiom a : 1 = 1\n' });
		assert.deepEqual([answer.module, answer.line], ['Solution', 3]);
	});
});
