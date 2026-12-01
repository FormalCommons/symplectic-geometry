/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.LocalSection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# The preferred local section of a principal bundle, in the charted total space

Let `P` be a fibre bundle over a manifold `B` whose model fibre is a group `G` that is a manifold,
such as a principal `G`-bundle. Tau Ceti's `TauCeti.PrincipalBundle.preferredSection G P b` is the
preferred local section of `P` at `b`, as a map into the charted total space
`TauCeti.ManifoldTotalSpace G P`, and Tau Ceti proves that it is `C^n` at `b`
(`TauCeti.PrincipalBundle.contMDiffAt_preferredSection`). This file relates it to the topological
preferred local section `TauCeti.PrincipalBundle.localSection G P b` of
`Topology/FiberBundle/Principal/LocalSection.lean`, and adds what holds on the whole base set of
the preferred trivialization at `b` and under pull-back.

## Main results

* `TauCeti.PrincipalBundle.preferredSection_eqOn`: on the base set of the preferred trivialization
  at `b`, the preferred section at `b` is the image of `⟨y, localSection G P b y⟩` under
  `TauCeti.ManifoldTotalSpace.homeomorph G P`.
* `TauCeti.PrincipalBundle.contMDiffOn_preferredSection`: for a `C^n` fibre bundle, it is `C^n`
  on the base set of the preferred trivialization at `b`, by Tau Ceti's
  `TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_symm`, and so is
  `y ↦ ⟨y, localSection G P b y⟩` in the charted total space
  (`TauCeti.PrincipalBundle.contMDiffOn_homeomorph_mk_localSection`).
* `TauCeti.PrincipalBundle.mdifferentiableAt_preferredSection_of_mem_baseSet`: it is then
  differentiable at each point of that base set.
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

/-- Over the base set of the preferred trivialization at `b`, the preferred section at `b` is the
image of `⟨y, localSection G P b y⟩` under `TauCeti.ManifoldTotalSpace.homeomorph`. -/
theorem preferredSection_eqOn [∀ b, Nonempty (P b)] (b : B) :
    Set.EqOn (preferredSection G P b)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩)
      (trivializationAt G P b).baseSet := fun y hy ↦ by
  rw [← (ManifoldTotalSpace.homeomorph G P).symm_apply_eq, homeomorph_symm_preferredSection hy,
    mk_localSection hy]

variable {G P} in
/-- Near each point `y` of the base set of the preferred trivialization at `b`, the preferred
section at `b` is `y ↦ ⟨y, localSection G P b y⟩`, read in the charted total space through
`TauCeti.ManifoldTotalSpace.homeomorph`. At `y = b`, use `mem_baseSet_trivializationAt`. -/
theorem preferredSection_eventuallyEq [∀ b, Nonempty (P b)] {b y : B}
    (hy : y ∈ (trivializationAt G P b).baseSet) :
    preferredSection G P b =ᶠ[𝓝 y]
      fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩ :=
  (preferredSection_eqOn G P b).eventuallyEq_of_mem
    ((trivializationAt G P b).open_baseSet.mem_nhds hy)

variable {G P} in
/-- Near `b`, the preferred section at `b` of the pull-back `f *ᵖ P` along a continuous map `f`
takes at `y` the value at `f y` of the preferred local section of `P` at `f b`
(`TauCeti.PrincipalBundle.localSection_pullback`). -/
theorem preferredSection_pullback [∀ b, Nonempty (P b)] {B' : Type*} [TopologicalSpace B']
    {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) (b : B') :
    preferredSection G ((f : B' → B) *ᵖ P) b =ᶠ[𝓝 b] fun y ↦
      ManifoldTotalSpace.homeomorph G ((f : B' → B) *ᵖ P)
        ⟨y, (localSection G P (f b) (f y) : ((f : B' → B) *ᵖ P) y)⟩ := by
  filter_upwards [preferredSection_eventuallyEq
      (mem_baseSet_trivializationAt G ((f : B' → B) *ᵖ P) b),
    (map_continuous f).continuousAt.preimage_mem_nhds
      ((trivializationAt G P (f b)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt G P (f b)))] with y hy hfy
  rw [hy, localSection_pullback f hfy]

variable {G P} (IB IG n)

/-- The preferred section of a `C^n` fibre bundle `P` at `b` is `C^n` on the base set of the
preferred trivialization at `b`. -/
theorem contMDiffOn_preferredSection [ContMDiffFiberBundle n G P IB IG] (b : B) :
    ContMDiffOn IB (IB.prod IG) n (preferredSection G P b) (trivializationAt G P b).baseSet := by
  refine ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (trivializationAt G P b)).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := (1 : G))))
    fun y hy ↦ (trivializationAt G P b).mem_target.2 hy).congr fun y hy ↦ ?_
  rw [Function.comp_apply, id, ← homeomorph_symm_preferredSection hy,
    Homeomorph.apply_symm_apply]

/-- For a `C^n` fibre bundle `P`, the map `y ↦ ⟨y, localSection G P b y⟩`, read in the charted
total space through `TauCeti.ManifoldTotalSpace.homeomorph`, is `C^n` on the base set of the
preferred trivialization at `b`. -/
theorem contMDiffOn_homeomorph_mk_localSection [ContMDiffFiberBundle n G P IB IG]
    [∀ b, Nonempty (P b)] (b : B) :
    ContMDiffOn IB (IB.prod IG) n
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩)
      (trivializationAt G P b).baseSet :=
  (contMDiffOn_preferredSection n IB IG b).congr fun _ hy ↦ (preferredSection_eqOn G P b hy).symm

variable {n IB IG} in
/-- The preferred section of a `C^n` fibre bundle `P` at `b`, `n ≠ 0`, is differentiable at each
point of the base set of the preferred trivialization at `b`. -/
theorem mdifferentiableAt_preferredSection_of_mem_baseSet [ContMDiffFiberBundle n G P IB IG]
    (hn : n ≠ 0) {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet) :
    MDifferentiableAt IB (IB.prod IG) (preferredSection G P b) y :=
  ((contMDiffOn_preferredSection n IB IG b).contMDiffAt
    ((trivializationAt G P b).open_baseSet.mem_nhds hy)).mdifferentiableAt hn

end TauCeti.PrincipalBundle

end
