#!/usr/bin/env python3
"""Names that the library and Tau Ceti both declare.

    python3 -I .github/name-clashes.py [LIBRARY_ROOT [TAUCETI_ROOT]]
    python3 -I .github/name-clashes.py --self-test

LIBRARY_ROOT holds `SymplecticGeometry/` (default: the working directory);
TAUCETI_ROOT holds `TauCeti/` (default: LIBRARY_ROOT/.lake/packages/TauCeti,
where Lake puts Tau Ceti's source).

A library declaration with the same full name as a declaration of Tau Ceti
breaks every file that imports both modules. `lake build` does not see it
unless some library file imports both, and the library builds only the Tau
Ceti modules that it imports, a small part of Tau Ceti. So this reads the
names from the text of the two source trees. It builds nothing, imports
nothing and runs no Lean, and takes some seconds.

Tau Ceti's modules under `TauCeti/Examples/` are left out: they are not
part of what Tau Ceti has (AGENTS.md, *Use what exists*), and the library
does not import them.

What it reads: the declarations that a keyword introduces (`theorem`,
`lemma`, `def`, `abbrev`, `instance` with a name, `structure`, `class`,
`inductive`, `opaque`, `alias`), with the namespaces around them, outside
comments and strings. It skips `private` declarations, whose names cannot
clash. It does not see the names that Lean generates (structure
projections, `to_additive` names, the names of anonymous instances), so it
can miss a clash. A name that it reports is declared in both trees, in the
files it names.

It prints each shared name with the files, and ends with 1 if there is one,
with 0 if there is none, and with 2 if a tree is missing. To clear a name,
remove the library's declaration if Tau Ceti's says the same, and rename it
if not (AGENTS.md, *Use what exists*).
"""
import os
import re
import sys

TOKEN = re.compile(r'/-|-/|--|"')


def strip(text):
    """The text without comments, with every string emptied."""
    out = []
    keep = 0      # start of the text not yet copied
    pos = 0
    depth = 0     # of nested block comments
    n = len(text)
    while True:
        m = TOKEN.search(text, pos)
        if not m:
            if depth == 0:
                out.append(text[keep:])
            break
        tok, at = m.group(), m.start()
        pos = m.end()
        if depth:
            if tok == '/-':
                depth += 1
            elif tok == '-/':
                depth -= 1
                if depth == 0:
                    keep = pos
                    out.append('\n')
            continue
        if tok == '/-':
            out.append(text[keep:at])
            depth = 1
        elif tok == '--':
            out.append(text[keep:at])
            end = text.find('\n', at)
            if end < 0:
                keep = n
                break
            keep = pos = end
        elif tok == '"':
            if at > 0 and text[at - 1] == "'" and at + 1 < n and text[at + 1] == "'":
                continue                      # the character '"'
            j = at + 1
            while True:
                k = text.find('"', j)
                if k < 0:
                    k = n - 1
                    break
                b, q = 0, k - 1
                while q >= 0 and text[q] == '\\':
                    b, q = b + 1, q - 1
                if b % 2 == 0:
                    break
                j = k + 1
            out.append(text[keep:at])
            out.append('""')
            keep = pos = k + 1
    return ''.join(out)


PART = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)"
NAME = re.compile(PART + r'(?:\.' + PART + r')*')
ATTR = r'(?:@\[[^\]\n]*\]\s*)*'
MODS = r'((?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*)'
KEYS = (r'(theorem|lemma|def|abbrev|instance|structure|inductive|opaque|'
        r'class\s+inductive|class\s+abbrev|class|alias)')
DECL = re.compile(r'^\s*' + ATTR + MODS + KEYS + r'\s+(.*)$')
NAMESPACE = re.compile(r'^\s*namespace\s+(\S+)')
SECTION = re.compile(r'^\s*' + ATTR + r'(?:(?:public|private|noncomputable)\s+)*section\b[ \t]*(\S*)')
MUTUAL = re.compile(r'^\s*mutual\b')
END = re.compile(r'^\s*end\b[ \t]*(\S*)')
PRIORITY = re.compile(r'^\(\s*priority\b[^)]*\)\s*')


def names(text):
    """The full names that the text declares, in order."""
    stack = []          # (kind, name): kind is 'namespace', 'section' or 'mutual'
    found = []
    for line in strip(text).split('\n'):
        if not line.strip():
            continue
        m = NAMESPACE.match(line)
        if m:
            stack.append(('namespace', m.group(1)))
            continue
        m = SECTION.match(line)
        if m:
            stack.append(('section', m.group(1)))
            continue
        if MUTUAL.match(line):
            stack.append(('mutual', ''))
            continue
        m = END.match(line)
        if m:
            name = m.group(1)
            if name:
                # Close what the name says, and what was left open inside it.
                for i in range(len(stack) - 1, -1, -1):
                    if stack[i][1] == name:
                        del stack[i:]
                        break
                else:
                    if stack:
                        stack.pop()
            elif stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if not m:
            continue
        mods, key, rest = m.group(1), m.group(2), m.group(3)
        if 'private' in mods.split():
            continue
        if key == 'instance':
            rest = PRIORITY.sub('', rest)
        local = []
        if key == 'alias' and rest.startswith('⟨'):
            inner = rest[1:rest.find('⟩')] if '⟩' in rest else ''
            local = [p.strip() for p in inner.split(',')]
        else:
            n = NAME.match(rest)
            if n:
                after = rest[n.end():n.end() + 1]
                # `instance : Foo` has no name; a name ends at a space, a
                # binder, a colon, or the universes `.{u}`.
                if after == '' or after in ' \t:([{⦃.':
                    local = [n.group()]
        prefix = [e[1] for e in stack if e[0] == 'namespace']
        for name in local:
            if not name or name == '_' or not NAME.fullmatch(name):
                continue
            if name.startswith('_root_.'):
                found.append(name[len('_root_.'):])
            else:
                found.append('.'.join(prefix + [name]))
    return found


def tree(root, top, skip=None):
    """name -> the files under root/top that declare it, but for root/skip."""
    where = {}
    base = os.path.join(root, top)
    skipped = os.path.join(root, skip) if skip else None
    for folder, subfolders, files in os.walk(base):
        if skipped and folder == skipped:
            subfolders[:] = []
            continue
        for f in files:
            if not f.endswith('.lean'):
                continue
            path = os.path.join(folder, f)
            try:
                with open(path, encoding='utf-8') as h:
                    text = h.read()
            except (OSError, UnicodeDecodeError) as e:
                print(f'name-clashes: cannot read {path}: {e}', file=sys.stderr)
                continue
            rel = os.path.relpath(path, root)
            for name in names(text):
                where.setdefault(name, []).append(rel)
    return where


SAMPLE = r'''
/- a comment with theorem hidden /- and a nested def hidden2 -/ still one -/
namespace A.B
/-- A docstring: `theorem inDoc : True`. -/
@[simp] theorem foo : True := trivial   -- theorem inLineComment
protected lemma C.bar {α} : True := trivial
private def secret := 1
def withString := "theorem inString : True"
instance : Inhabited Nat := ⟨0⟩
instance (priority := 100) named : Inhabited Nat := ⟨0⟩
section S
noncomputable def baz.{u} := 0
end S
alias ⟨left, _⟩ := foo
alias other := foo
theorem _root_.Top.level : True := trivial
mutual
  inductive Even
  inductive Odd
end
end A.B
@[expose] public section
class inductive K
structure «odd name» where
end
'''
EXPECTED = ['A.B.foo', 'A.B.C.bar', 'A.B.withString', 'A.B.named', 'A.B.baz', 'A.B.left',
            'A.B.other', 'Top.level', 'A.B.Even', 'A.B.Odd', 'K', '«odd name»']


def self_test():
    got = names(SAMPLE)
    if got == EXPECTED:
        print('name-clashes: self-test passed')
        return 0
    print(f'name-clashes: self-test FAILED\n  expected {EXPECTED}\n  got      {got}')
    return 1


def main(argv):
    if argv == ['--self-test']:
        return self_test()
    lib_root = argv[0] if argv else '.'
    tc_root = argv[1] if len(argv) > 1 else os.path.join(lib_root, '.lake', 'packages', 'TauCeti')
    for root, top in ((lib_root, 'SymplecticGeometry'), (tc_root, 'TauCeti')):
        if not os.path.isdir(os.path.join(root, top)):
            print(f'name-clashes: no folder {top} in {root}', file=sys.stderr)
            return 2
    lib = tree(lib_root, 'SymplecticGeometry')
    tc = tree(tc_root, 'TauCeti', skip=os.path.join('TauCeti', 'Examples'))
    shared = sorted(set(lib) & set(tc))
    print(f'name-clashes: {len(lib)} names in the library, {len(tc)} in Tau Ceti, {len(shared)} in both')
    for name in shared:
        print(f'{name}\n    library:  {", ".join(sorted(set(lib[name])))}\n    Tau Ceti: {", ".join(sorted(set(tc[name])))}')
    return 1 if shared else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
