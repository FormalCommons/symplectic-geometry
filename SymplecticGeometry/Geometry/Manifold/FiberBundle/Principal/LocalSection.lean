/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.LocalSection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
import TauCeti.Topology.FiberBundle.Trivialization
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# The preferred local section of a principal bundle, in the charted total space

Let `P` be a fibre bundle over a manifold `B` whose model fibre is a group `G` that is a manifold,
such as a principal `G`-bundle. Tau Ceti's `TauCeti.PrincipalBundle.preferredSection G P b` is the
preferred local section of `P` at `b`, as a map into the charted total space
`TauCeti.ManifoldTotalSpace G P`, and Tau Ceti proves that it is `C^n` at `b`
(`TauCeti.PrincipalBundle.contMDiffAt_preferredSection`). This file relates it to the topological
preferred local section `TauCeti.PrincipalBundle.localSection G P b` of
`Topology/FiberBundle/Principal/LocalSection.lean`, which it is everywhere, read in the charted
total space, and adds what holds on the whole base set of the preferred trivialization at `b` and
under pull-back.

## Main results

* `TauCeti.PrincipalBundle.preferredSection_eq_homeomorph_mk_localSection`: the preferred section
  at `b` is `y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩`. Tau Ceti's lemmas
  on sections, stated for maps of this form, apply to it through this equality.

* `TauCeti.PrincipalBundle.mdifferentiableAt_preferredSection_of_mem_baseSet`: the preferred section
  at `b` of a `C^n` fibre bundle is differentiable at each point of the base set of the
  preferred trivialization at `b`.
* `TauCeti.PrincipalBundle.preferredSection_pullback`: near `b`, the preferred section at `b` of a
  pull-back `f *ᵖ P` is that of `P` at `f b`, composed with `f`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5
  (local sections of a principal bundle and its local trivializations).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Topology

namespace TauCeti.PrincipalBundle

variable {n : ℕ∞ω} {𝕜 B : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  (G : Type*) {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*}
  [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G]
  [ChartedSpace HG G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]

/-- The preferred section of `P` at `b` takes `y` to the value at `y` of the preferred local
section `TauCeti.PrincipalBundle.localSection G P b`, as a point of the charted total space. -/
theorem preferredSection_apply [∀ b, Nonempty (P b)] (b y : B) :
    preferredSection G P b y = ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩ := by
  rw [preferredSection_def, localSection_def]

/-- The preferred section of `P` at `b` is the preferred local section
`TauCeti.PrincipalBundle.localSection G P b`, read in the charted total space. -/
theorem preferredSection_eq_homeomorph_mk_localSection [∀ b, Nonempty (P b)] (b : B) :
    preferredSection G P b =
      fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩ :=
  funext (preferredSection_apply G P b)

variable {G P} in
/-- Near `b`, the preferred section at `b` of the pull-back `f *ᵖ P` along a continuous map `f`
takes at `y` the value at `f y` of the preferred local section of `P` at `f b`
(`TauCeti.PrincipalBundle.localSection_pullback`). -/
theorem preferredSection_pullback [∀ b, Nonempty (P b)] {B' : Type*} [TopologicalSpace B']
    {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) (b : B') :
    preferredSection G ((f : B' → B) *ᵖ P) b =ᶠ[𝓝 b] fun y ↦
      ManifoldTotalSpace.homeomorph G ((f : B' → B) *ᵖ P)
        ⟨y, (localSection G P (f b) (f y) : ((f : B' → B) *ᵖ P) y)⟩ := by
  filter_upwards [(map_continuous f).continuousAt.eventually_mem_baseSet_trivializationAt G P]
    with y hfy
  rw [preferredSection_apply, localSection_pullback f hfy]

variable {G P} in
/-- The preferred section of a `C^n` fibre bundle `P` at `b`, `n ≠ 0`, is differentiable at each
point of the base set of the preferred trivialization at `b`. -/
theorem mdifferentiableAt_preferredSection_of_mem_baseSet [ContMDiffFiberBundle n G P IB IG]
    (hn : n ≠ 0) {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet) :
    MDifferentiableAt IB (IB.prod IG) (preferredSection G P b) y :=
  ((contMDiffOn_preferredSection (n := n) (IB := IB) (IG := IG) b).contMDiffAt
    ((trivializationAt G P b).open_baseSet.mem_nhds hy)).mdifferentiableAt hn

end TauCeti.PrincipalBundle

end
