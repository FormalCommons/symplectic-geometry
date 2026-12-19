#!/usr/bin/env node
// Names that the library and Tau Ceti both declare.
//
//     node .github/name-clashes.mjs [LIBRARY_ROOT [TAUCETI_ROOT]]
//     node .github/name-clashes.mjs --self-test
//
// LIBRARY_ROOT holds `SymplecticGeometry/` (default: the working directory);
// TAUCETI_ROOT holds `TauCeti/` (default: LIBRARY_ROOT/.lake/packages/TauCeti,
// where Lake puts Tau Ceti's source).
//
// A library declaration with the same full name as a declaration of Tau Ceti
// stops every file that imports both modules from loading, unless both are
// theorems with the same statement; and then the library repeats Tau Ceti,
// which AGENTS.md rules out (*Use what exists*). `lake build` does not see
// it unless some library file imports both, and the library builds only the
// Tau Ceti modules that it imports, a small part of Tau Ceti. So this reads the
// names from the text of the two source trees. It builds nothing, imports
// nothing and runs no Lean, and takes some seconds. It is written for Node
// because the agents' jobs and CI both have it.
//
// Tau Ceti's modules under `TauCeti/Examples/` are left out: they are not
// part of what Tau Ceti has (AGENTS.md, *Use what exists*), and the library
// does not import them.
//
// What it reads: the declarations that a keyword introduces (`theorem`,
// `lemma`, `def`, `abbrev`, `instance` with a name, `structure`, `class`,
// `inductive`, `opaque`, `alias`), with the namespaces around them, outside
// comments and strings. It skips `private` declarations, whose names cannot
// clash, and, in a file that starts with `module`, every declaration that
// is not public (neither in a `public section` nor marked `public`): no
// other file sees such a declaration, so its name cannot clash either.
//
// What it does not read, so that it can miss a clash: the names that Lean
// generates (structure projections, constructors, the lemmas of `simps`
// and `to_additive`, the names of anonymous instances), and a declaration
// whose keyword does not start its line or whose attribute, on the same
// line, has brackets inside.
//
// It prints each shared name with the files, and ends with 1 if there is
// one, with 0 if there is none, and with 2 if it could not read a tree. To
// clear a name, remove the library's declaration if Tau Ceti's says the
// same or more, and move its uses to Tau Ceti's, specialized where needed;
// rename it if not (AGENTS.md, *Use what exists*, and *Files* for a public
// copy of a declaration that Tau Ceti keeps `private`).
import fs from 'node:fs';
import path from 'node:path';

// Comments and strings.

const OUTSIDE = /\/-|--|"|«/g;   // what can start a comment, a string or a quoted name
const INSIDE = /\/-|-\//g;        // inside a block comment, which nests

// The text without its comments, and with every string emptied.
function strip(text) {
  const out = [];
  const n = text.length;
  let keep = 0;     // start of the text not yet copied
  let pos = 0;
  let depth = 0;    // of nested block comments
  for (;;) {
    const re = depth ? INSIDE : OUTSIDE;
    re.lastIndex = pos;
    const m = re.exec(text);
    if (!m) {
      if (!depth) out.push(text.slice(keep));
      break;
    }
    const tok = m[0];
    const at = m.index;
    pos = re.lastIndex;
    if (depth) {
      if (tok === '/-') depth++;
      else if (--depth === 0) {
        keep = pos;
        out.push('\n');
      }
    } else if (tok === '/-') {
      out.push(text.slice(keep, at));
      depth = 1;
    } else if (tok === '--') {
      out.push(text.slice(keep, at));
      const end = text.indexOf('\n', at);
      if (end < 0) break;
      keep = pos = end;
    } else if (tok === '«') {
      // A quoted name ends on its line; a lone « is not one.
      const end = text.indexOf('»', pos);
      const line = text.indexOf('\n', pos);
      if (end >= 0 && (line < 0 || end < line)) pos = end + 1;
    } else {
      // The characters '"' and '\"' are not strings.
      const before = text[at - 1];
      if (text[at + 1] === "'" && (before === "'" || (before === '\\' && text[at - 2] === "'"))) continue;
      // A raw string, r"…" or r#"…"#, has no escapes.
      let h = at;
      while (h > 0 && text[h - 1] === '#') h--;
      const raw = h > 0 && text[h - 1] === 'r' && !(h > 1 && /[\p{L}\p{N}_'.]/u.test(text[h - 2]));
      let end = n;
      if (raw) {
        const close = '"' + '#'.repeat(at - h);
        const k = text.indexOf(close, pos);
        if (k >= 0) end = k + close.length;
      } else {
        for (let j = pos; ;) {
          const k = text.indexOf('"', j);
          if (k < 0) break;
          let slashes = 0;
          for (let q = k - 1; q >= 0 && text[q] === '\\'; q--) slashes++;
          if (slashes % 2 === 0) {
            end = k + 1;
            break;
          }
          j = k + 1;
        }
      }
      out.push(text.slice(keep, at), '""');
      keep = pos = end;
    }
  }
  return out.join('');
}

// Names, as Lean writes them: parts joined by dots, a part being an
// identifier or anything between « and ».

const START = String.raw`[\p{L}_℀-⅏]`;
const REST = String.raw`[\p{L}\p{N}_'!?℀-⅏]`;
const PART = String.raw`(?:«[^»\n]*»|${START}${REST}*)`;
const NAME = String.raw`${PART}(?:\.${PART})*`;
// Where a keyword ends: `\b` knows only ASCII, and `endπ` is a name.
const STOP = String.raw`(?!${REST})`;
const PARTS = new RegExp(PART, 'gu');
const WHOLE_NAME = new RegExp(`^${NAME}$`, 'u');
const LEADING_NAME = new RegExp(`^${NAME}`, 'u');

// The commands that open and close a scope, and the declarations, each at
// the start of a line. A name may stand on the line after its keyword; the
// name of an `end` only if that line is indented, since a command is not.
const ATTR = String.raw`(?:@\[[^\]\n]*\][ \t]*)*`;
const MODS = String.raw`(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*`;
const KEYS = String.raw`theorem|lemma|def|abbrev|instance|structure|inductive|opaque|class[ \t]+inductive|class[ \t]+abbrev|class|alias`;
const EVENT = new RegExp(
  String.raw`^[ \t]*(?:` +
    String.raw`namespace\s+(?<namespace>${NAME})` +
    String.raw`|${ATTR}(?<sectionMods>(?:(?:public|noncomputable|meta)\s+)*)(?<section>section)${STOP}(?:[ \t]+(?<sectionName>${NAME}))?` +
    String.raw`|(?<mutual>mutual)${STOP}` +
    String.raw`|(?<end>end)${STOP}(?:[ \t]+(?<endName>${NAME})|[ \t]*\n[ \t]+(?<endNameBelow>${NAME})[ \t]*$)?` +
    String.raw`|${ATTR}(?<mods>${MODS})(?<key>${KEYS})\s+(?:\(\s*priority${STOP}[^)\n]*\)\s*)?(?<rest>[^\n]*)` +
  ')', 'gmu');

const parts = (name) => name.match(PARTS) ?? [];

// The names that a declaration's line gives, without its namespaces.
function declared(key, rest) {
  if (key === 'alias' && rest.startsWith('⟨')) {
    const close = rest.indexOf('⟩');
    return close < 0 ? [] : rest.slice(1, close).split(',').map((s) => s.trim());
  }
  const m = LEADING_NAME.exec(rest);
  if (!m) return [];           // `instance : Foo` has no name
  const after = rest.slice(m[0].length);
  // A name ends at the end of the line, a space, a binder, a colon, or the
  // universes `.{u}`. Anything else is a name that this does not read.
  if (!/^(?:$|[ \t:(\[{⦃]|\.\{)/u.test(after)) return [];
  // `deriving instance A, B for C` declares no A.
  if (key === 'instance' && /^\s*(?:,|for\b)/.test(after)) return [];
  return [m[0]];
}

// The full names that the text declares for other files, in order.
function names(text) {
  const stripped = strip(text.replaceAll('\r\n', '\n'));
  // In a file that starts with `module`, only what is public is seen
  // outside it; in another file, everything that is not `private`.
  const isModule = /^module[ \t]*$/.test(stripped.trimStart().split('\n', 1)[0]);
  // Each scope: a namespace's part (or null for a section or `mutual`), and
  // whether it is a `public section`. `namespace A.B` opens two.
  const scopes = [];
  const found = [];
  for (const m of stripped.matchAll(EVENT)) {
    const g = m.groups;
    if (g.namespace) {
      for (const part of parts(g.namespace)) scopes.push({ part, isPublic: false });
    } else if (g.section) {
      const isPublic = g.sectionMods.split(/\s+/).includes('public');
      const count = g.sectionName ? parts(g.sectionName).length : 1;
      for (let i = 0; i < count; i++) scopes.push({ part: null, isPublic });
    } else if (g.mutual) {
      scopes.push({ part: null, isPublic: false });
    } else if (g.end) {
      // `end A.B` closes two scopes, a bare `end` one.
      const name = g.endName ?? g.endNameBelow;
      const count = name ? parts(name).length : 1;
      for (let i = 0; i < count; i++) scopes.pop();
    } else {
      const mods = g.mods.split(/\s+/);
      if (mods.includes('private')) continue;
      if (isModule && !mods.includes('public') && !scopes.some((s) => s.isPublic)) continue;
      const prefix = scopes.filter((s) => s.part !== null).map((s) => s.part);
      for (const name of declared(g.key.split(/\s+/)[0], g.rest)) {
        if (name === '_' || !WHOLE_NAME.test(name)) continue;
        if (name.startsWith('_root_.')) found.push(name.slice('_root_.'.length));
        else found.push([...prefix, name].join('.'));
      }
    }
  }
  return found;
}

// name -> the files under root/top that declare it, but for those under
// root/skip. Ends the run if a file cannot be read as UTF-8.
function tree(root, top, skip) {
  const where = new Map();
  const decoder = new TextDecoder('utf-8', { fatal: true });
  const skipped = skip && path.join(root, skip);
  const walk = (folder) => {
    if (folder === skipped) return;
    let entries;
    try {
      entries = fs.readdirSync(folder, { withFileTypes: true });
    } catch (e) {
      console.error(`name-clashes: cannot read ${folder}: ${e.message}`);
      process.exit(2);
    }
    for (const entry of entries) {
      const file = path.join(folder, entry.name);
      if (entry.isDirectory()) walk(file);
      else if (entry.isFile() && entry.name.endsWith('.lean')) {
        let text;
        try {
          text = decoder.decode(fs.readFileSync(file));
        } catch (e) {
          console.error(`name-clashes: cannot read ${file}: ${e.message}`);
          process.exit(2);
        }
        const relative = path.relative(root, file);
        for (const name of names(text)) {
          if (!where.has(name)) where.set(name, new Set());
          where.get(name).add(relative);
        }
      }
    }
  };
  walk(path.join(root, top));
  return where;
}

// A sample with the shapes that are easy to read wrongly.
const SAMPLE = String.raw`
/- a comment with theorem hidden /- and a nested def hidden2 -/ still one --/
namespace A.B
/-- A docstring: theorem inDoc : True. -/
@[simp] theorem foo : True := trivial   -- theorem inLineComment
protected lemma C.bar {α} : True := trivial
private def secret := 1
def withString := "theorem inString : True"
def withRaw := r#"a " and
theorem inRawString : True"#
def quote := '"'
theorem «odd -- name» : True := trivial
theorem usesEnd : True := by
  endπAux a
  sectionOf b
instance : Inhabited Nat := ⟨0⟩
instance (priority := 100) named : Inhabited Nat := ⟨0⟩
instance (priority := 100)
    namedBelow : Inhabited Nat := ⟨0⟩
deriving instance Repr for Thing
deriving
instance Hashable for Thing
def guillemet : Char := '«'
/-- theorem inDocAfterGuillemet : True -/
section S
noncomputable def baz.{u} := 0
end S
alias ⟨left, _⟩ := foo
alias other := foo
theorem _root_.Top.level : True := trivial
theorem
    below : True := trivial
theorem Foo.℘_add : True := trivial
mutual
  inductive Even
  inductive Odd
end
end B
theorem inA : True := trivial
end A
namespace C
namespace D
theorem inCD : True := trivial
end C.D
namespace
  E
theorem inE : True := trivial
end
  E
@[expose] public section
class inductive K
end
namespace M
public meta section
end
theorem inM : True := trivial
end M
theorem last : True := trivial
`;
const EXPECTED = [
  'A.B.foo', 'A.B.C.bar', 'A.B.withString', 'A.B.withRaw', 'A.B.quote', 'A.B.«odd -- name»',
  'A.B.usesEnd', 'A.B.named', 'A.B.namedBelow', 'A.B.guillemet', 'A.B.baz', 'A.B.left', 'A.B.other', 'Top.level', 'A.B.below', 'A.B.Foo.℘_add',
  'A.B.Even', 'A.B.Odd', 'A.inA', 'C.D.inCD', 'E.inE', 'K', 'M.inM', 'last',
];

// A file that starts with `module`: only its public declarations count.
const MODULE_SAMPLE = String.raw`/-
A header comment.
-/
module

public import Foo

theorem hidden : True := trivial
public theorem shown : True := trivial
namespace N
theorem alsoHidden : True := trivial
@[expose] public section
theorem inPublic : True := trivial
section Inner
theorem inInner : True := trivial
end Inner
namespace P
private theorem stillPrivate : True := trivial
theorem inNamespace : True := trivial
end P
end
theorem hiddenAgain : True := trivial
end N
`;
const MODULE_EXPECTED = ['shown', 'N.inPublic', 'N.inInner', 'N.P.inNamespace'];

function selfTest() {
  let failed = 0;
  for (const [sample, expected] of [[SAMPLE, EXPECTED], [MODULE_SAMPLE, MODULE_EXPECTED]]) {
    const got = names(sample);
    if (JSON.stringify(got) !== JSON.stringify(expected)) {
      failed++;
      console.log(`name-clashes: self-test FAILED\n  expected ${expected.join(' ')}\n  got      ${got.join(' ')}`);
    }
  }
  if (!failed) console.log('name-clashes: self-test passed');
  return failed ? 1 : 0;
}

function main(argv) {
  if (argv.length === 1 && argv[0] === '--self-test') return selfTest();
  if (argv.length > 2 || argv.some((a) => a.startsWith('--'))) {
    console.error('usage: name-clashes.mjs [LIBRARY_ROOT [TAUCETI_ROOT]] | --self-test');
    return 2;
  }
  const libraryRoot = argv[0] ?? '.';
  const tauCetiRoot = argv[1] ?? path.join(libraryRoot, '.lake', 'packages', 'TauCeti');
  for (const [root, top] of [[libraryRoot, 'SymplecticGeometry'], [tauCetiRoot, 'TauCeti']]) {
    if (!fs.existsSync(path.join(root, top))) {
      console.error(`name-clashes: no folder ${top} in ${root}`);
      return 2;
    }
  }
  const library = tree(libraryRoot, 'SymplecticGeometry');
  const tauCeti = tree(tauCetiRoot, 'TauCeti', path.join('TauCeti', 'Examples'));
  if (library.size === 0 || tauCeti.size === 0) {
    console.error(`name-clashes: read ${library.size} names in the library and ${tauCeti.size} in Tau Ceti; one tree is not there`);
    return 2;
  }
  const shared = [...library.keys()].filter((name) => tauCeti.has(name)).sort();
  console.log(`name-clashes: ${library.size} names in the library, ${tauCeti.size} in Tau Ceti, ${shared.length} in both`);
  for (const name of shared) {
    console.log(`${name}\n    library:  ${[...library.get(name)].sort().join(', ')}\n    Tau Ceti: ${[...tauCeti.get(name)].sort().join(', ')}`);
  }
  if (shared.length === 0) return 0;
  const advice = 'for each name above, remove the declaration of the library if that of Tau Ceti says the same or more, and move its uses to that of Tau Ceti, specialized where needed; rename it if not (for a public copy of a private declaration of Tau Ceti, see AGENTS.md, Files)';
  console.log(process.env.GITHUB_ACTIONS === 'true'
    ? `::error::The library and Tau Ceti both declare ${shared.length} name(s): ${advice}.`
    : `name-clashes: ${advice}`);
  return 1;
}

process.exitCode = main(process.argv.slice(2));
