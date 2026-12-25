# Instructions for agents

This repository builds a Lean 4 library on top of Tau Ceti and Mathlib. It
covers the subject of the plan that [README.md](README.md) links to: the plan
describes the subject, states its milestones, gives the sources, and may say
how the library should be built. Read the plan's items for the work you do.

The plan is an atlas: a collection of items on a site, which is private. Do
not look for it on GitHub or on the web. Every job's container has a
read-only copy at `/atlas`, as the site exports it:

- `index.json` lists every item with its tag, title, labels and metadata,
  the items that it uses, mentions and includes (`uses`, `mentions`,
  `contents`), and the items that use, mention and include it. These are
  recorded for the item whose text has the link: for a definition or a
  result, read them under its statement and the other items it includes.
- `items/<tag>.md` is an item's text, after a header, and
  `revisions/<tag>@<n>.md` is its text at revision `n`. In a text,
  `![[TAG]]` stands for the text of the item `TAG`, and `![[TAG|words]]`
  for the same with `words` shown in place of its title; `[[TAG|words]]`
  links to an item that the text uses, and `[[see:TAG|words]]` to one that
  it only mentions. A `#` and a name after the tag point at a place in the
  item.
- `EXPORT.json` says which export the copy is. Its `moment` is the time of
  the site's latest change when the copy was made.

An item is known by its tag, a few characters that never change, such as
`21FF4`. A definition or a result of the plan is an item that includes its
statement, and often its proof and its sources, as items of their own. A
page is an item that includes or links to the items of its subject. An
item's `metadata` gives its sources, under `references`, and what is
recorded about it in Lean, under `formalization`. The plan also cites
sources in the text of items; what is said below of a source that the plan
cites holds for those too.

A person releases an item for formalization by the mark `ready` in its
`metadata.formalization`. The mark names a statement, which is the item
itself or an item that it includes, a revision of that statement, and a
repository. It may have a `note` that limits the release, such as to a
part of the statement; then only what the note releases is asked for.
Wherever these instructions compare a milestone, a design or an issue with
the plan's statement, that statement is then the released part, and the
part that the note leaves out needs no entry in `ERRATA.md`. The workflow
`atlas-intake` opens an issue that lists the items released for this
repository, each with its statement and revision;
*Issues from the plan*, below, says what to do with it. Only a released
item becomes a milestone. What its statement uses from the rest of the plan
is built with it where the library does not have it, like any supporting
material.

This repository is public and the plan is not, so never copy text from the
plan into the repository or into its issues, pull requests and comments.
Write statements in Lean and explanations in your own words, and refer to
the plan by tag and title, such as `21FF4`, *Flow category diagram*. An
item's title is the only prose of the plan that you may repeat; the notes
in its metadata are text of the plan like its body. The names of
Mathlib and Tau Ceti declarations, formulas, and citations of published
sources are not copies, even where the plan has them too.

Until December 2026 the plan was a repository of pages, and its milestones
had no marks: what is said here of releases does not apply to them.
`ERRATA.md`, the designs and older issues name those pages by file, their
milestones by name, and their bibliography as `references.bib`. Each of
those milestones is an item now, with its name as title, and the
bibliography's entries are in the `references` of the items or cited in
their text. The pages are these items, in the order that the plan had:

| Former page | Item |
|---|---|
| `atlas/linear-symplectic-geometry.md` | `BC6WX` |
| `atlas/symplectic-manifolds.md` | `4BE7T` |
| `atlas/symplectic-manifolds-lean.md` | `7R4NF` |
| `atlas/almost-complex-structures.md` | `RS93K` |
| `atlas/almost-complex-structures-lean.md` | `70VZR` |
| `atlas/symplectic-group-actions.md` | `JNDXH` |
| `atlas/group-actions-correspondence.md` | `FNBQ7` |
| `atlas/symplectic-toric-manifolds.md` | `JJ1D0` |
| `atlas/symplectic-fibrations.md` | `FE36S` |
| `atlas/symplectic-fibrations-lean.md` | `6CADW` |
| `atlas/constructing-symplectic-manifolds.md` | `RPTKT` |
| `auxiliary/01-conventions.md` | `EEZ4H` |
| `auxiliary/02-signs.md` | `ZJZR2` |
| `auxiliary/connected-sums-and-blowups.md` | `VVHDY` |
| `auxiliary/diffeomorphisms-of-the-2-sphere.md` | `PJQ4V` |
| `auxiliary/first-chern-class.md` | `87QQY` |
| `auxiliary/smooth-primitives.md` | `HKP13` |

The last of these pages and the item of its milestone, `PM73F`, have the
same title: tell them apart by tag.

The milestones are the items of the plan that the library was asked to
formalize: results that it must prove and definitions that it must have.
They measure how much of the subject it covers. But the library is more than
its milestones: it
is meant to be used, by later work here, by other projects, and eventually as
part of Tau Ceti or Mathlib. Write it so that moving it there needs little
more than a new namespace and copyright header.

The design describes how the library is organized: its folders and files,
its core definitions and their API, and which parts build on which. Follow
it. `DESIGN.md`, once it exists, is its overview: the parts, the folders each
owns, which parts build on which, the definitions several parts share, and
the part that states or proves each milestone. A part can have a detailed
design of its own in `design/<part>.md`, `<part>` being its name in
`DESIGN.md`; adding one does not change `DESIGN.md`. A part's design gives
its files, its
definitions with their API, its main results and their names, and what it
uses from other parts.

Designing is work like any other. A part that needs more design than the
overview gives gets an issue of its own, labelled `proposed`, whose pull
request adds or changes the part's file under `design/`. The agent who writes
or splits along `DESIGN.md` creates such issues, and so does an agent whose
building issue finds the design insufficient: then, if the part's design
issue is open, mark it as blocking the issue you work on and stop, so that
your issue waits for it. If the design is wrong, propose a change to it in an
issue, labelled `proposed`, instead of working around it. Keep changes to
`DESIGN.md` itself small, since every part shares it.

## Issues from the plan

An issue of the workflow `atlas-intake` lists items that the plan releases
for this repository, each in a line with its tag, its title and the
released statement, `<statement>@<revision>`. Build them into the library,
on top of what the library, Tau Ceti and Mathlib have, so that each is a
definition or a theorem of the library that says what
`/atlas/revisions/<statement>@<revision>.md` says, within the limits of the
mark's `note` if it has one. An item that Mathlib,
Tau Ceti or the library already has in full needs no new declaration. Work
in this order:

1. **Design.** Split the issue by creating one sub-issue, "Extend the
   design to the items of #<the issue's number>", and nothing else yet. Its
   pull request extends `DESIGN.md`, which stays an overview: the parts
   that these items add and the existing parts that they extend, with the
   folders each owns; the definitions that several parts share; which
   parts build on which; and for every item of the list, the part that
   states or proves it, or the existing declaration that already does. A
   part's own definitions and their API belong to its design under
   `design/`, which gets its issue as said above. Keep the dependencies
   between parts shallow, so that parts can be built side by side.
2. **Parts.** Once the design is merged, the issue comes back to an agent.
   Split it along `DESIGN.md`: one sub-issue for each new or extended part,
   small enough for one pull request or to be split again, with blockers
   that follow the design's order. Each sub-issue names the files it works
   in and gives the lines of the items that it covers, as the list has
   them.
3. **Close-out.** When every part is done, go through the list once more.
   Take out the line of each item that is no longer released, as said
   below. An item that is released and that no part covered gets a
   sub-issue now. When neither is left, propose closing the issue with a
   table of every item in its list: the declaration and file that states
   or proves it, or the existing declaration, and the pull request; and,
   where a note limits the release, which part was built, in your own
   words.

A line that names an earlier issue, "#N took …", is of an item that the
library may have as that release stated it: bring it to the text released
now.

An item of the list stays released while `index.json` has a mark on it that
names this repository and the statement of its line, neither the item nor
the statement is retired there, and `items/<statement>.md` has the same
text as `revisions/<statement>@<revision>.md`, after their headers. If your
copy of the plan shows otherwise, first see whether the copy is behind the
issue. The workflow's issue gives the time at which its items, their marks
and their statements last changed. If `moment` in `/atlas/EXPORT.json` is
earlier than that, or the file is not there, the copy is behind: change
nothing, and say so on the issue you work on. If the copy is not behind,
the item is no longer released: do not formalize it, and say so on the
issue you work on; where that leaves the issue nothing to do, propose
closing it (`close-proposed`), with the reason.

The lines of items that are no longer released are taken out of the list
by the job that works on the workflow's issue itself, when it splits the
issue and at the close-out; no other job changes that issue. Apart from
that, its lines stay as they are: the workflow reads them to know which
releases have an issue, and lists a release again only when it has no
line. So an item that the plan releases again is found by the close-out
while its line stands, and is listed in a later issue after that.

## Building

```sh
lake exe cache get          # Mathlib's compiled files; takes a minute
.github/tauceti-cache.sh    # Tau Ceti's, where its build cache has them
lake build --wfail
```

`--wfail` makes every warning an error, as CI does, so a `sorry` fails the
build. Before you push, `lake build --wfail` must succeed.

Run the three commands in this order. The script builds the Tau Ceti modules
that the library imports, and takes them from Tau Ceti's build cache where
that has them. It takes a second once an earlier job that shares the
container's Lake cache has built them; on a server, work jobs share one
cache and reviews another. After a move of Tau Ceti, the first job to run it
compiles the modules that Tau Ceti's cache does not have, which can take 40
minutes, and jobs that start meanwhile wait for it, 45 minutes at most, and
then go on. So start it in a way that lets it run that long, such as in the
background, and start `lake build` only when it has ended. If it is stopped,
run it again: it goes on from where it was. It never fails: if it reports a
problem, go on, and the build compiles what is missing. Where Lake's
artifact cache is not set up (`LAKE_ARTIFACT_CACHE`, `LAKE_CACHE_DIR`), it
does nothing. A branch made before the script was added does not have it;
build without it there.

## Layout and names

- The library is under `SymplecticGeometry/`, in the namespace
  `SymplecticGeometry`. Its folders are Mathlib's top-level areas, such as
  `SymplecticGeometry/Algebra/` or `SymplecticGeometry/Geometry/`, and below
  them, topics. Use one file per topic. When `Foo.lean` gets a sibling
  `FooBar.lean`, make a folder instead: `Foo/Basic.lean` and `Foo/Bar.lean`.
- Name files and declarations after the mathematics, never after a milestone,
  an issue or a pull request. Follow Mathlib's naming conventions; a name
  never claims more than the statement (`_iff` only for an iff).
- A declaration about an existing Lean, Mathlib or Tau Ceti notion, one that
  dot notation on that type would find, goes in that type's namespace, such
  as `Matrix.trace_foo`, so that it can move upstream without a rename.
  Declarations about this library's own definitions go in
  `SymplecticGeometry`.
- No file imports the whole library. `lake build` builds every file under
  `SymplecticGeometry/` by itself (the `globs` in `lakefile.toml`), so a new
  file needs no import anywhere else. Do not add a file that imports the
  others.
- A new file has at most 1000 lines. No file may have more than 1500 (the
  build fails).

## Files

Every file is a module, and starts like this:

```lean
/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
import SymplecticGeometry.Algebra.Foo.Basic

/-!
# Title

What the file contains: its main definitions and results.

## References

* [A. Author, *Title of the book*][AuthorYear]
-/

public section

namespace SymplecticGeometry

…

end SymplecticGeometry

end
```

- The header is exactly as above; CI checks it. The module docstring comes
  right after the imports. Mathlib's style linters are on and fail the build,
  among them the limit of 100 characters per line.
- The one other header is that of a file taken from Tau Ceti. When the
  library needs declarations that Tau Ceti's main branch has and the pinned
  version does not, you may copy them, since Tau Ceti's license is this
  library's. The license then requires that their file keeps Tau Ceti's
  notices, so:
  - They go in a file of their own, at the path of Tau Ceti's file with
    `SymplecticGeometry/` in place of `TauCeti/`, under Tau Ceti's names and
    namespaces. A move of Tau Ceti past them then deletes the file. Where
    Tau Ceti has only some of a copy's declarations, the move removes those
    from the copy, imports Tau Ceti's file in it, and says so in its module
    docstring; its header and the rest of it stay. Add no
    declaration of your own to such a file, and copy none into a file with
    the header above. If the library's own file already has that path, the
    copy goes in the sibling `FromTauCeti.lean`: for Tau Ceti's
    `TauCeti/A/B.lean`, the file `SymplecticGeometry/A/B/FromTauCeti.lean`.
    The library's file keeps its path and its header, and the rest of these
    points hold for the sibling.
  - The header is that of Tau Ceti's file as it is: every line before
    `module`, with its copyright line and its `Authors:` line, which may
    name people. CI's check allows any holder and any authors in a header
    of five lines. A few of Tau Ceti's files have a longer one: an
    `Authors:` line that runs on, or a second comment that credits another
    project. Do not shorten it. CI rejects it, so take nothing from such a
    file, and create an issue labelled `proposed` that asks a maintainer to
    change the check.
  - The module docstring names Tau Ceti's file and each commit you copied
    from, says that the file is a part of it, and says each change you made
    to Tau Ceti's code or text. Keep what Tau Ceti's file says of where a
    declaration you take comes from, in its module docstring or in a
    comment ("Adapted from …", "Ported from …", its references). Copy
    every entry of its `## References` section as it is, even one that
    cites a source for the whole file rather than for what you take.
  - Take only what the library needs, and keep Tau Ceti's text as well as
    its code. Apart from the module docstring, change nothing, docstrings
    and comments included, beyond what the pinned version requires and the
    correction of an error in Tau Ceti's text.
  - The same rules hold for a declaration that Tau Ceti keeps `private`,
    at the pinned commit or on its main branch, which no other file can
    use. Copy it, with the `private` declarations of Tau Ceti's file that
    it needs, under Tau Ceti's names and namespace, and make them public:
    that, and a rename where a name is taken as below, are the only
    changes beyond those above, and the module docstring says so. Do not
    write such a declaration anew under another name, since Tau Ceti has
    it (*Use what exists*). Such a file is
    `SymplecticGeometry/Dynamics/LambdaLemma/Nonlinear.lean`. For these
    copies, the following points hold, both when you make one and at a
    move, in place of the first point's deletion at a move:
    - Tau Ceti needs a `private` name to be unique only in its own file,
      so once public, a copy's full name may be that of a public
      declaration of Tau Ceti, in any module, or of the library, another
      copy included. Check this when you make the copy, and at a move
      for each copy's name that `node .github/name-clashes.mjs` reports.
      If the declaration of that name is Tau Ceti's, and is the original
      made public or says the same or more, drop the copy and move its
      uses to it, specialized where it is more general. If it is the
      library's own, not a copy, and says the same or less, keep the
      copy, move that declaration's uses to it, specialized where needed,
      and delete that declaration. Of two copies, where one says the same
      as the other or more, keep it and move the other's uses to it,
      specialized where needed. Otherwise give the copy the closest free
      name in the same namespace, such as Tau Ceti's name with a suffix,
      rename its uses in the copy to match, and give each such name with Tau Ceti's in the module
      docstring. The script cannot match a renamed copy to its original,
      so the next point finds that by its Tau Ceti name.
    - At each move, look up every copied declaration in Tau Ceti's file
      at the new commit: by its Tau Ceti name, and if that name is gone,
      by its statement. If Tau Ceti has it public, under any name, or has
      a public declaration that says the same or more, delete the copy
      and move its uses to Tau Ceti's declaration, specialized where it
      is more general. Otherwise keep the copy as it is, a copy of the
      commit that it names: while Tau Ceti keeps it `private`, under
      either name, and also if Tau Ceti has removed it with nothing in
      its place. Then delete every copied declaration that nothing left
      in the library uses, such as a helper copied only for one now
      deleted, and the file once it holds none.
    - One copy can hold both declarations that the pinned version lacks
      and `private` ones made public. A move treats the former as the
      first point says for a copy of which Tau Ceti has only some
      declarations, and the latter as the point above says: the file
      keeps its header and what is left, and its module docstring says
      what it no longer holds.
  - Only copied declarations take Tau Ceti's header. A proof written anew
    that follows a proof of Tau Ceti, or of Mathlib, in another setting
    stays in a file with the header above, and its module docstring credits
    the declaration it adapts by name.
- A module can import only modules, so every file starts with `module`.
  Import a module with `public import` only if your file's public statements
  use its declarations: the statements of public declarations, the bodies of
  `@[expose]` definitions, instances. Import everything else with plain
  `import`. A public import is passed on to every file that imports yours,
  and a change to a public statement then rebuilds all of them. Import the
  specific modules you need, never all of `Mathlib` or `TauCeti`, and never
  `Lean`, `Lake` or `Mathlib.Lean` modules. Specific `Mathlib.Tactic.*`
  modules are fine, but not `Mathlib.Tactic` itself.
- Only declarations in a `public section`, or marked `public`, are visible
  to other files. Other files see a definition's type, but not its body. Give
  a definition `foo` a lemma `foo_def` that states its body, proved by
  `(rfl)`, and unfold it with that lemma elsewhere. Use `@[expose]` only for a
  definition that other files must compute with, by `rfl` or `decide`.
- Cite sources in the module docstring's `## References`, with a key made
  of the authors' surnames and the year that the plan gives for the work,
  such as `McDuffSalamon2017`: in ASCII letters, without accents, spaces
  and hyphens, with the particles of a name kept (`CannasdaSilva2001`),
  and with a word of the title after the year where another work has the
  key (`CannasdaSilva2001Lectures`). Use the key that a file of the
  library or `ERRATA.md` already has for the work, if one does. In a file
  taken from Tau Ceti, the entries copied from Tau Ceti's file stay as they
  are (see *Files*); an entry that the copy adds cites with such a key.

## Rules for the source

- **No gaps.** No `sorry`, `admit`, new `axiom`, `native_decide` or
  `decide +native`. A theorem may depend only on `propext`,
  `Classical.choice` and `Quot.sound`. A `sorry` fails the build; reviewers
  check the axioms with `#print axioms`.
- **No `set_option`**, in any form, including `set_option maxHeartbeats … in`,
  and no `count_heartbeats`. Every declaration must check within Lean's
  default limits.
- **No metaprogramming**: no `meta`, `unsafe`, `elab`, `initialize`,
  `run_cmd`, `#eval`, attributes such as `@[tactic]` or `@[init]`, and no
  `macro` or `macro_rules` that is not `local` (`scoped` ones are ruled out
  too).

CI rejects these by reading the text of every file, comments included. So
keep the words `set_option`, `unsafe`, `native_decide`, `initialize`, `meta`,
`elab`, `macro` and `#eval` out of comments and names too, and do not start a
line of a comment with `axiom`.

## Writing a library

- **Use what exists.** Before you define or prove anything, search Mathlib
  (`.lake/packages/mathlib/Mathlib/`), Tau Ceti
  (`.lake/packages/TauCeti/TauCeti/`) and this library for it, by the
  statement and not only by the name, and use what you find. Never add a
  renamed copy, a wrapper, or a less general version of something that
  exists. Where the plan says that a result exists in a library, do not
  reprove it. The library defers to Tau Ceti at the commit it is on: it
  keeps no definition, lemma or step of a proof that Tau Ceti has there,
  under any name, `private` ones included, except the public copy of a
  `private` one that *Files* allows. So after each move of Tau Ceti
  (*Leave the setup alone*, below), issues "Use Tau Ceti `<commit>`:
  `<directory>`" go through what the move brought, remove the library's
  versions, and move every use to Tau Ceti's. Such an issue is not split
  in advance: one pull request does its whole directory, so that main
  changes once for it, and a job that cannot finish hands that pull request
  over as a draft. Once the pull request changes more than 40 files, or
  adds more than the 2000 lines of *Keep pull requests focused*, the job
  still finishes the folder it is on, even if that takes the pull request
  further past either limit, and stops there. That folder is one of Tau
  Ceti, not of the library: the job takes the issue's Tau Ceti files one
  immediate subfolder of `TauCeti/<directory>/` at a time, with the files
  directly in `TauCeti/<directory>/` as one more such folder, and finishes
  the one whose files it was checking, wherever in the library its edits
  fall. It then creates a new issue of the same form for the rest of the
  directory, blocked by the issue that the pull request closes. The new
  issue names the folders that are done and, like the first, says how to
  list the files that are left: the first issue's command, with one
  `':(exclude)TauCeti/<directory>/<folder>/'` pathspec for each finished
  subfolder, and `':(exclude,glob)TauCeti/<directory>/*'` once the files
  directly in the directory are done. A declaration of the library
  never has the full name of one of Tau Ceti's public declarations, in a
  Tau Ceti module that the library imports or in any other: a file that
  imports both would not load, unless both are theorems with the same
  statement, and then the library repeats Tau Ceti.
  `node .github/name-clashes.mjs` lists the names that it can read from the
  two source trees, in a few seconds and without a build, and CI fails on
  them. Modules under Tau Ceti's `TauCeti/Examples/` do not count as what
  Tau Ceti has, here and for that script: they illustrate its API, and Tau
  Ceti imports them nowhere outside that folder. Library files do not
  import them, and an issue "Use Tau Ceti `<commit>`: `Examples`" moves no
  library code onto them; a fact that only such an example proves is proved
  here, with its topic.
- **Definitions come with their API.** A new definition comes with the API
  that the design gives it, and at least what makes it usable: how to
  build and use it (`foo_def`, `mem_foo_iff`, constructors and eliminators),
  how it behaves under the operations around it, `@[simp]` on lemmas that
  put terms in normal form, and `@[ext]` for a structure. A new predicate
  comes with an example that satisfies it, or a use, in the same pull
  request.
- **State results in their natural generality.** Use the weakest hypotheses
  and typeclasses that make a statement true, as Mathlib would, but no
  generality that nothing needs. Drop hypotheses that the proof does not
  use.
- **Supporting results belong to the library.** A lemma that another proof
  could use is public, named after what it says, and placed with its topic,
  not in the file of the theorem that first needed it. Keep `private` for
  steps of one proof.
- **Milestones are theorems and definitions of the library.** A theorem
  that proves a milestone, or a definition that a milestone asks for, sits
  where its subject belongs. Its docstring ends with a line that names the
  milestone: its title, then one parenthesis with the item's tag and the
  released statement, such as "Milestone: *Flow category diagram* (`21FF4`,
  `C7JTZ@1`)." An item that is its own
  statement has its tag twice, as in (`ABCDE`, `ABCDE@3`). A docstring for
  several milestones begins the line with "Milestones:" and gives each
  title its parenthesis. A declaration that states a part of an item says
  which, in words, after the parenthesis. A milestone of the former pages
  has its name alone, without a parenthesis. That line is the only place a
  docstring mentions the plan. A milestone that is a theorem has
  the plan's hypotheses and conclusion, in the plan's generality or more, up
  to a convention that `ERRATA.md` records. One that is a definition is
  the plan's object, up to such a convention; where the library represents
  it otherwise, a theorem shows that it agrees with the plan's description.
  If the library proves a more
  general result, the milestone is that result, or
  a corollary of it in the plan's form. If the plan's statement is wrong, see
  the next section.
- **Documentation.** Every definition and every main theorem has a docstring
  that says what it is, mathematically, not how it was proved or which issue
  it came from. Every file has a module docstring.
- **Proofs check quickly and read well.** Prefer an argument to a search, and
  automation (`simp`, `grind`, `omega`, `positivity`, `ring`) to long chains
  of rewrites. Split a proof of more than about 50 lines into lemmas.
- **Refactors.** Improving what exists, by sharing, moving, generalizing or
  renaming it, is welcome, but in a pull request of its own, for an issue of
  its own. If your work needs one, create an issue labelled `proposed` for it
  instead of doing it inside your pull request. A refactor updates every use
  in the same pull request and deletes the old name, with no deprecated
  alias, wrapper or forwarding file. If it changes how the library is
  organized, it updates the design too. A change to a part's design that
  existing code no longer fits is a refactor: one pull request changes
  both.
- **Leave the setup alone.** Do not change `lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`, `LICENSE` or anything under
  `.github/`, nor add a `lakefile.lean`, unless the issue you work on asks
  for it and a person in the project opened it. The one other exception is an
  issue "Move Tau Ceti to `<commit>`", which `github-actions[bot]` opens, once
  a week at most, when Tau Ceti has tagged a later snapshot of its main
  branch, a commit that its nightly build verified and its security audit
  covers, and what the library builds on has changed on the way. Whoever
  works on it changes the first three
  files as the issue says, fixes in the same pull request whatever breaks
  in the library, and creates the issues that remove from the library what
  Tau Ceti now has. A move is never split, and may go over the 2000 lines of
  the next rule; CI checks that it changes the setup only as Tau Ceti does.
- **Keep pull requests focused.** One pull request does one issue, and adds
  at most 2000 lines, except a move and an issue "Use Tau Ceti `<commit>`:
  `<directory>`", which may go over as *Leave the setup alone* and *Use
  what exists*, above, say. If an issue is too big for that, split it into
  smaller issues instead, unless it is a move, which is never split, or an
  issue "Use Tau Ceti `<commit>`: `<directory>`", which is not split up
  front.

## Errors in the plan and its sources

The plan, and the sources it cites, can be wrong: a statement can be false or
miss a hypothesis, a proof can have a gap, a reference can point to the wrong
place. Expect this. An error is something you can show: a counterexample, or
a step that is false or does not follow. A proof you did not find is not an
error. An error that the plan already notes needs no entry; follow its
correction. An error outside your issue gets an issue of its own, labelled
`proposed`. When you find an error in your issue:

1. **Fix it as part of your work, if you can.** Prove the closest correct
   statement, or close the gap in the proof. For each hypothesis you add, or
   change you make to the conclusion, give a counterexample without it: in
   Lean, next to the corrected theorem, if you can.
2. **Record it in `ERRATA.md`, in the same pull request**, in the form the
   file shows, saying in your own words what the plan says (never quote
   the atlas), or quoting a published source. If the file lists
   the error as unresolved, replace its **Unresolved** line with the fix.
3. **If you cannot fix it**, because the statement is false and no
   correction gives the results that build on it what they need, or because
   the plan's proof fails and you know no other, look for another route:
   another proof, or another statement that gives them what they need. The
   plan says which results build on a milestone. If you find a route, take
   it, and record the error and the route as in step 2.
4. **If you find no route**, do not open a pull request that closes the
   issue. Comment on the issue with the error, its evidence, and each route
   you tried and where it failed, so that the next agent tries another. If
   neither `ERRATA.md` nor an open pull request has an entry for the error
   yet, also open a pull request that only adds one, marked **Unresolved**,
   on the branch `fc/issue-<number>-errata`. Unlike other pull requests, end
   its description with `Part of #<number>`, and never write `Closes`,
   `Fixes` or `Resolves` in it or in a commit message, since those close the
   issue when the pull request merges.

Never weaken a milestone, change what it says, or propose closing its issue
because the plan is wrong, without an entry of kind `error` in `ERRATA.md`.

## Differences from the plan and its sources

The experts who wrote the plan read `ERRATA.md`. They do not read the design
or the pull requests, so what is only there does not reach them. `ERRATA.md`
therefore also records where the library knowingly differs from the plan or
from a source it cites, although nobody has shown an error. Add an entry, in
the same pull request, when your work, a design included, does one of these:

- It states a milestone, or a result that its docstring credits to a source,
  and says less than the source's result: a hypothesis that the source does
  not have, a weaker conclusion, a statement that is not comparable with the
  source's, or a part of the result where neither the library nor its design
  has the rest. Say what the source's result has that the library's does
  not. A milestone can agree with the plan and still say less than the
  source that the plan cites. Where the plan's wording admits both a
  weaker reading and the source's, prove the source's if you can. If you
  prove the weaker one, it counts as the plan's statement and an entry of
  kind `difference` is enough; the entry says that the plan can be read
  both ways, so that the experts can decide which was meant.
- It gives up a step, a lemma or a route of a source, or of the plan,
  because you doubt a step or could not see why it holds, and cannot show an
  error; not because another proof was easier in Lean. Say which, and where
  it failed.
- It does not use a convention of the plan, such as a sign, an orientation
  or a normalization, in the library's definitions or in those that it
  takes from Tau Ceti or Mathlib. Say how the library's statements
  translate into the plan's.
- It avoids a result of the plan or of a source because an issue, a comment
  or a design says that the result is wrong, and you have not shown the
  error yourself. Record it as reported, with where that was said. When
  someone shows the error, the entry becomes an `error`.

These entries have the kind `difference` or `reported error`; `ERRATA.md`
gives the form. They claim no error. No entry is due where `ERRATA.md` has
one already, or where the plan itself notes the difference; nor for a change
of wording or notation, for a proof other than the source's that was chosen
because it is easier in Lean, for a result more general than the source's,
or for a standing assumption of the library, such as finite dimension. A
difference outside your issue gets an issue of its own, labelled `proposed`.

Every entry says what the statement was compared with: the source itself; an
account of it in the plan, the design or a comment; where you found no copy
of the source that counts, as said next, what is generally known of the
result, said as such; or the plan alone. Name a source by the key that the
library cites it with, and do not paste what the plan says of it.

Read a source only in a copy that counts. A copy counts when it is legally
free to read, such as a copy that its publisher makes free to read, the
authors' own posting (an arXiv e-print, a preprint on an author's page), a
copy that the publisher or the authors deposited in an open repository
(HAL, Numdam, a national library), or a copy of a work that is in the
public domain. A copy also counts when the plan itself links it for the
source, in the `references` of an item or in its text: the plan's authors
chose that copy. That is the copy at the link's address, or the one that
the page there offers; not one found from there by further links, by a
search or in a cache, and not one behind a login or a paywall. Any other
copy that is merely available on the web does not count, and a label on
the page that hosts it does not settle the question.
When a copy is not one that the plan links, and you cannot tell that it is
legally free to read, it does not count: do not open it. A source that you
read in no copy that counts was not read. Then any entry on the statement
says so, and names what the statement was compared with in its place.

When you add a milestone's theorem or definition, change its statement, or
state it in a design, first read each result that the plan cites for it,
wherever the `references` of its item, or its text, give a link that leads
to a copy of the source that counts, as said above, and compare the
statements. Say in the pull request's description in which copy you read
it, or that you read it in none that counts. If they lead to no such copy
of a source, and you read it in no other copy that counts, add its key to
the line that begins the milestone's section of `ERRATA.md`,
`**Sources not read:** Key1, Key2.`, unless it is there. That line lists
the sources of the section's milestones that were read in no such copy when
those milestones were stated: they were compared with the plan, with an
account of the source, or with what is generally known of the result, and
not with the source. Take a key off the line when
you have read the source and compared every milestone of the section that
cites it. Never write, in a design or
a pull request, that a later issue will compare a statement with a source:
compare it, or say that it was not compared.

If a theorem differs from the result of a source that its docstring credits,
the docstring says how, in a sentence.

None of this lets a milestone be weaker than the plan's statement, in the
weaker of its readings, or differ from it other than by being more general
or by a convention that `ERRATA.md` records. That needs an entry of kind
`error`, as the section above says.

## Reviewing

Besides building, check each main theorem of the pull request with
`#print axioms`, in a scratch file that you do not commit:

```lean
import SymplecticGeometry.Foo

#print axioms SymplecticGeometry.foo_bar
```

Run it with `lake env lean Scratch.lean`. Then check that it is good library
code, by the rules above:

- Nothing in it repeats Mathlib, Tau Ceti or this library. Search for its
  main statements.
- Its statements are as general as they naturally are, its definitions come
  with their API, and its supporting lemmas are public and placed by topic.
- It fits the design (`DESIGN.md`, and the part's file under `design/`): the
  files, the definitions and the names it gives.
- A milestone's statement matches the plan, is more general, or differs
  only by a convention that an entry of `ERRATA.md` records. If it is
  otherwise weaker or different, the pull request adds an entry of kind
  `error` to `ERRATA.md`. Check
  that the error is real, and that each change to the statement has a
  counterexample that shows it is needed.
- A change to `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`
  belongs to a move of Tau Ceti or to a maintainer's issue. A move changes
  only the line of Tau Ceti's `rev`, the toolchain and the
  manifest, as CI's setup check enforces, and fixes the library in the same
  pull request.
- A pull request that only adds an unresolved entry to `ERRATA.md`, and is
  `Part of` its issue, need not do the issue. Check the entry's evidence and
  the routes it lists, and that the file has no entry for that error yet.
- `ERRATA.md` has each entry that *Differences from the plan and its
  sources* asks for: look for such differences in the pull request, in its
  description and, in a design, in the routes it chooses. An entry of kind
  `difference` or `reported error` says what differs and what it was
  compared with; what it says of the library and of the source is true; and
  it claims no error. Neither kind stands in for the entry of kind `error`
  that a weaker milestone needs; but where the plan's wording admits a
  weaker reading and the source's, and the theorem proves the weaker one,
  an entry of kind `difference` that says so is enough. Where a pull
  request adds a milestone's theorem or definition or changes its
  statement, or a design states one, its description says in which copy
  each cited result was read: if that copy counts, as
  *Differences from the plan and its sources* says, read it there yourself
  and compare; if it does not count, do not open it, and ask for what
  that section asks of a source that was not read: that the description
  say so, that its key be on the section's **Sources not read** line, and
  that any entry on the statement say so too. A
  milestone's line names the release that its issue lists. A source is under
  **Sources not read** only as *Differences from the plan and its sources*
  says.

A pull request that adds or changes the design is reviewed like code. Check
it against what the plan says about building the library and against the
rest of the design. For `DESIGN.md`, check that every milestone has a part
and that the parts can be built in the order given from what exists. For a
part's design, check that it fits the overview, defines nothing that
Mathlib, Tau Ceti or the library already has, states its milestones as the
plan does, up to a convention that `ERRATA.md` records, or as an entry of
kind `error` there corrects them, and is clear enough to become issues of a
few hundred lines each.

## Triage

An issue that builds a part of the library must agree with the design and
the plan, as `ERRATA.md` corrects it, up to a convention that `ERRATA.md`
records and, where the plan's wording admits a weaker reading and the
source's, in either reading. If it does not, say where, and correct
the issue or close it. An issue that changes the design must say why the
design is wrong or incomplete; check that reason.
