/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.LocalSection
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic

/-!
# The preferred local section of a principal bundle, in the charted total space

Let `P` be a fibre bundle over a manifold `B` whose model fibre is a group `G` that is a manifold,
such as a principal `G`-bundle. This file reads the preferred local section
`TauCeti.PrincipalBundle.localSection G P b` of `Topology/FiberBundle/Principal/LocalSection.lean`
as a map `B → TauCeti.ManifoldTotalSpace G P` into Tau Ceti's charted total space, through
`TauCeti.ManifoldTotalSpace.homeomorph G P`. This is the form in which forms on the total space
are pulled back along it.

## Main definitions

* `TauCeti.PrincipalBundle.manifoldLocalSection G P b`: the preferred local section of `P` at `b`,
  as a map into the charted total space.

## Main results

* `TauCeti.PrincipalBundle.contMDiffAt_manifoldLocalSection`: it is `C^n` at `b`, with no
  smoothness of the coordinate changes; this is Tau Ceti's
  `TauCeti.ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm`.
* `TauCeti.PrincipalBundle.contMDiffOn_manifoldLocalSection`: for a `C^n` fibre bundle, it is
  `C^n` on the base set of the preferred trivialization at `b`, by Tau Ceti's
  `TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_symm`.
* `TauCeti.PrincipalBundle.mdifferentiableAt_manifoldLocalSection`: it is then differentiable at
  each point of that base set.
* `TauCeti.PrincipalBundle.mfderiv_projContMDiffMap_manifoldLocalSection`: where it is
  differentiable, the derivative of the projection after that of the section is the identity.
  The proof is that of Tau Ceti's `Bundle.mfderiv_proj_comp_mfderiv_of_proj_comp_eq_id`, for
  sections of a vector bundle, here in the charted total space.
* `TauCeti.PrincipalBundle.manifoldLocalSection_pullback`: near `b`, the preferred local section
  at `b` of a pull-back `f *ᵖ P` is that of `P` at `f b`, composed with `f`.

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
  [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG} [One G] [TopologicalSpace G]
  [ChartedSpace HG G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)]

/-- The preferred local section of `P` at `b` (`TauCeti.PrincipalBundle.localSection`), read as a
map into the charted total space `TauCeti.ManifoldTotalSpace G P`. -/
def manifoldLocalSection (b y : B) : ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩

/-- The preferred local section at `b` in the charted total space is the image of
`⟨y, localSection G P b y⟩` under `TauCeti.ManifoldTotalSpace.homeomorph`. -/
theorem manifoldLocalSection_def (b y : B) :
    manifoldLocalSection G P b y = ManifoldTotalSpace.homeomorph G P ⟨y, localSection G P b y⟩ :=
  (rfl)

/-- Reading the preferred local section at `b` back in the total space gives the point
`⟨y, localSection G P b y⟩`. -/
@[simp]
theorem homeomorph_symm_manifoldLocalSection (b y : B) :
    (ManifoldTotalSpace.homeomorph G P).symm (manifoldLocalSection G P b y) =
      ⟨y, localSection G P b y⟩ := by
  rw [manifoldLocalSection_def, Homeomorph.symm_apply_apply]

variable {G P} in
/-- Near `b`, the preferred local section at `b` of the pull-back `f *ᵖ P` along a continuous map
`f`, in the charted total space, takes at `y` the value at `f y` of the preferred local section of
`P` at `f b` (`TauCeti.PrincipalBundle.localSection_pullback`). -/
theorem manifoldLocalSection_pullback {B' : Type*} [TopologicalSpace B'] {K : Type*}
    [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) (b : B') :
    manifoldLocalSection G ((f : B' → B) *ᵖ P) b =ᶠ[𝓝 b] fun y ↦
      ManifoldTotalSpace.homeomorph G ((f : B' → B) *ᵖ P)
        ⟨y, (localSection G P (f b) (f y) : ((f : B' → B) *ᵖ P) y)⟩ := by
  filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds
    ((trivializationAt G P (f b)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P (f b)))]
    with y hy
  rw [manifoldLocalSection_def, localSection_pullback f hy]

variable {G P} (IB IG n)

/-- The preferred local section of `P` at `b`, in the charted total space, is `C^n` at `b`. -/
theorem contMDiffAt_manifoldLocalSection (b : B) :
    ContMDiffAt IB (IB.prod IG) n (manifoldLocalSection G P b) b :=
  (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm b
    (1 : G)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by rw [manifoldLocalSection_def, localSection_def])

/-- The preferred local section of a `C^n` fibre bundle `P` at `b`, in the charted total space,
is `C^n` on the base set of the preferred trivialization at `b`. -/
theorem contMDiffOn_manifoldLocalSection [ContMDiffFiberBundle n G P IB IG] (b : B) :
    ContMDiffOn IB (IB.prod IG) n (manifoldLocalSection G P b)
      (trivializationAt G P b).baseSet := by
  refine ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (trivializationAt G P b)).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := (1 : G))))
    fun y hy ↦ (trivializationAt G P b).mem_target.2 hy).congr fun y hy ↦ ?_
  rw [manifoldLocalSection_def, mk_localSection hy, Function.comp_apply, id]

variable {n IB IG} in
/-- The preferred local section of a `C^n` fibre bundle `P` at `b`, `n ≠ 0`, in the charted total
space, is differentiable at each point of the base set of the preferred trivialization at `b`. -/
theorem mdifferentiableAt_manifoldLocalSection [ContMDiffFiberBundle n G P IB IG] (hn : n ≠ 0)
    {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet) :
    MDifferentiableAt IB (IB.prod IG) (manifoldLocalSection G P b) y :=
  ((contMDiffOn_manifoldLocalSection n IB IG b).contMDiffAt
    ((trivializationAt G P b).open_baseSet.mem_nhds hy)).mdifferentiableAt hn

/-- The projection of the charted total space after the preferred local section at `b` is the
identity of the base. -/
theorem projContMDiffMap_comp_manifoldLocalSection (b : B) :
    ⇑(ManifoldTotalSpace.projContMDiffMap n G P IB IG) ∘ manifoldLocalSection G P b = id := by
  ext y
  simp

variable {n IB IG} in
/-- At a point `y` where the preferred local section `s` of `P` at `b` is differentiable, such as
a point of the base set of the preferred trivialization at `b`, the derivative of the projection
of the charted total space at `s y` sends the derivative of `s` at `y` of a tangent vector `v`
back to `v`. -/
theorem mfderiv_projContMDiffMap_manifoldLocalSection {b y : B}
    (hs : MDifferentiableAt IB (IB.prod IG) (manifoldLocalSection G P b) y)
    (v : TangentSpace IB y) :
    mfderiv (IB.prod IG) IB (ManifoldTotalSpace.projContMDiffMap n G P IB IG)
        (manifoldLocalSection G P b y) (mfderiv IB (IB.prod IG) (manifoldLocalSection G P b) y v) =
      v := by
  refine (mfderiv_comp_apply (x := y) (ManifoldTotalSpace.mdifferentiable_projContMDiffMap _)
    hs v).symm.trans ?_
  rw [projContMDiffMap_comp_manifoldLocalSection, mfderiv_id, ContinuousLinearMap.id_apply]

end TauCeti.PrincipalBundle

end
