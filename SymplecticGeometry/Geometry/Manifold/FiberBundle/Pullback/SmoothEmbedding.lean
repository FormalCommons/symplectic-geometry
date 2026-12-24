/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Pull-backs of smooth fibre bundles along smooth embeddings

Tau Ceti's instance `TauCeti.ContMDiffFiberBundle.pullback` makes the pull-back `f *ᵖ E` of a
`C^n` fibre bundle a `C^n` fibre bundle when `f` is a bundled `C^n` map. For a smooth embedding
`f : TauCeti.SmoothEmbedding IB' IB n B' B`, `simp` writes the coercion of the underlying map
`⇑f.toContMDiffMap` as `⇑f` (`TauCeti.SmoothEmbedding.coe_toContMDiffMap`), and instance search
does not see through this coercion. This file gives the instance for the pull-back along `⇑f`
itself, so that statements about bundles pulled back along an embedding can be written in the
form that `simp` leaves alone.

## Main declarations

* `TauCeti.SmoothEmbedding.contMDiffFiberBundle_pullback`: `f *ᵖ E` is a `C^n` fibre bundle for
  a `C^n` embedding `f`.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {n : ℕ∞ω} {𝕜 B B' F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*} [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [∀ b, Nonempty (E b)]

/-- **The pull-back of a `C^n` fibre bundle along a `C^n` embedding is a `C^n` fibre bundle.**
This is `TauCeti.ContMDiffFiberBundle.pullback` for the map `⇑f.toContMDiffMap`, stated for the
coercion `⇑f` of the embedding. -/
instance contMDiffFiberBundle_pullback [ContMDiffFiberBundle n F E IB IF]
    (f : SmoothEmbedding IB' IB n B' B) : ContMDiffFiberBundle n F ((f : B' → B) *ᵖ E) IB' IF :=
  ContMDiffFiberBundle.pullback n IB' IF f.toContMDiffMap

end TauCeti.SmoothEmbedding

end
