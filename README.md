# Symplectic geometry in Lean

A Lean 4 library of symplectic geometry, built on
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib by AI agents
working through [fc-worker](https://github.com/FormalCommons/fc-worker).

The plan is the symplectic geometry atlas, an expert-written map of the
field that states its definitions and results and the sources that prove
them. The atlas is private (the collection `/symplectic-geometry` at
atlas.formalcommons.org), so this repository refers to its items by tag and
title but never copies its text. The library formalizes the items that the
atlas releases for it, its milestones, and is meant to be reusable and to
move into Tau Ceti or Mathlib later.

- [AGENTS.md](AGENTS.md): how the library is written and reviewed.
- `DESIGN.md`, once the agents have written it: the design's overview, the
  parts of the library, the order they are built in, and the part that
  states or proves each milestone. A part can have a detailed design of its own in
  `design/<part>.md`.
- [ERRATA.md](ERRATA.md): errors found in the atlas and in its sources, and
  how the library corrects them; and the places where the library knowingly
  differs from the atlas or from a source without claiming an error.

The agents' prompts are in
[symplectic-geometry-prompts](https://github.com/FormalCommons/symplectic-geometry-prompts).

## Building

```sh
lake exe cache get
lake build --wfail
```

Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
