/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Associated.TrivializationOfSection
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
import SymplecticGeometry.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# The smooth trivialization of an associated bundle given by a smooth local section

Let `P` be a principal `G`-bundle over a manifold `B`, with `G` a `C^n` Lie group acting
`C^n`-smoothly on a manifold `F`, and let `σ` be a section of `P` that is `C^n` on an open set `U`,
for the charts through the fibre. Read on the total space of `P ×_G F` charted through the fibre
(`TauCeti.ManifoldTotalSpace`), the trivialization
`TauCeti.AssociatedBundle.trivializationOfSection σ hU hσ`, which sends `[σ b, v]` to `(b, v)`, is
`C^n` on its source, with `C^n` inverse on its target. Smoothness of the coordinate changes of `P`
is not needed.

The coordinate change between two such trivializations is not changed by reading them on the
charted total space (`Bundle.Trivialization.coordChange_compHomeomorph`), so it is given by
`TauCeti.AssociatedBundle.coordChange_trivializationOfSection`.

The statements are the analogues for associated bundles of Tau Ceti's
`TauCeti.PrincipalBundle.contMDiffOn_trivializationOfSection` and
`TauCeti.PrincipalBundle.contMDiffOn_trivializationOfSection_symm`; the proof of the first one
reads the fibre coordinate in the preferred charts at the base point, as in the proof of Tau
Ceti's `TauCeti.AssociatedBundle.contMDiff_sectionFunction`.

## Main results

* `TauCeti.AssociatedBundle.contMDiffOn_trivializationOfSection`: the trivialization given by a
  `C^n` local section is `C^n` on its source, for the charts through the fibre.
* `TauCeti.AssociatedBundle.contMDiffOn_trivializationOfSection_symm`: its inverse is `C^n` on
  its target.
* `TauCeti.AssociatedBundle.isContMDiff_trivializationOfSection`: both together, as
  `Bundle.Trivialization.IsContMDiff`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7 (associated bundles of smooth principal bundles and smooth actions).
-/

public section

open Bundle Set TauCeti
open scoped Manifold Topology ContDiff

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω} {𝕜 B G F : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsTopologicalGroup G]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F] [MulAction G F]
  [ContinuousSMul G F] [ContMDiffSMul IG IF n G F]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {σ : ∀ b, P b} {U : Set B} {hU : IsOpen U}
  {hσ : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ b)) U}

/-- The trivialization of `P ×_G F` given by a section `σ` that is `C^n` on an open set `U` is
`C^n` on its source, as a map from the total space, charted through the fibre, to `B × F`. -/
theorem contMDiffOn_trivializationOfSection [LieGroup IG n G]
    (hσ' : ContMDiffOn IB (IB.prod IG) n (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U) :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n
      ((trivializationOfSection σ hU hσ).compHomeomorph
        (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm)
      ((trivializationOfSection σ hU hσ).compHomeomorph
        (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm).source := by
  set h := ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
  have hproj := ManifoldTotalSpace.contMDiff_proj n F (AssociatedBundle G P F) IB IF
  intro x₀ hx₀
  rw [Trivialization.compHomeomorph_source, (trivializationOfSection σ hU hσ).source_eq,
    baseSet_trivializationOfSection] at hx₀
  set pr := ManifoldTotalSpace.proj F (AssociatedBundle G P F)
  set b₀ := pr x₀
  -- Near `x₀`, the fibre coordinate is `g⁻¹ • w`, where `w` is the fibre coordinate in the
  -- preferred chart of `P ×_G F` at `b₀` and `g` the coordinate of `σ` in that of `P`.
  have hσx : ContMDiffAt (IB.prod IF) (IB.prod IG) n
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨pr x, σ (pr x)⟩) x₀ :=
    (hσ'.contMDiffAt (hU.mem_nhds hx₀)).comp (f := pr) x₀ (hproj x₀)
  have hg := (ManifoldTotalSpace.contMDiffAt_iff.1 hσx).2
  have hA := ManifoldTotalSpace.contMDiffAt_trivializationAt_snd (E := AssociatedBundle G P F) n
    IB IF x₀
  have hsnd : ContMDiffAt (IB.prod IF) IF n
      (fun x ↦ (trivializationOfSection σ hU hσ (h.symm x)).2) x₀ := by
    refine (hg.inv.smul hA).congr_of_eventuallyEq ?_
    filter_upwards [(hproj x₀).continuousAt.eventually_mem_baseSet_trivializationAt G P]
      with x hx
    exact trivializationOfSection_snd_eq_inv_smul σ hU hσ hx
  refine (((hproj x₀).prodMk hsnd).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).contMDiffWithinAt
  rw [Trivialization.compHomeomorph_apply]
  exact Prod.ext (trivializationOfSection_fst σ hU hσ _) rfl

/-- The inverse of the trivialization of `P ×_G F` given by a section `σ` that is `C^n` on an open
set `U` is `C^n` on its target, as a map from `B × F` to the total space, charted through the
fibre. -/
theorem contMDiffOn_trivializationOfSection_symm
    (hσ' : ContMDiffOn IB (IB.prod IG) n (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U) :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n
      (OpenPartialHomeomorph.symm <| Trivialization.toOpenPartialHomeomorph <|
        (trivializationOfSection σ hU hσ).compHomeomorph
          (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm)
      ((trivializationOfSection σ hU hσ).compHomeomorph
        (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm).target := by
  rw [Trivialization.compHomeomorph_target, (trivializationOfSection σ hU hσ).target_eq,
    baseSet_trivializationOfSection]
  refine (ContMDiffOn.totalSpaceMk_associatedBundleMk (f := Prod.fst) (p := fun x ↦ σ x.1)
    (hσ'.comp contMDiffOn_fst fun _ (hx : _ ∈ U ×ˢ univ) ↦ hx.1) contMDiffOn_snd).congr fun x _ ↦ ?_
  rw [Trivialization.compHomeomorph_symm_apply, trivializationOfSection_symm_apply,
    Homeomorph.symm_symm]

/-- The trivialization of `P ×_G F` given by a section `σ` that is `C^n` on an open set `U`, read
on the total space charted through the fibre, is `C^n` on its source with `C^n` inverse on its
target. -/
theorem isContMDiff_trivializationOfSection [LieGroup IG n G]
    (hσ' : ContMDiffOn IB (IB.prod IG) n (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U) :
    ((trivializationOfSection σ hU hσ).compHomeomorph
      (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm).IsContMDiff n IB IF
        (IB.prod IF) :=
  ⟨contMDiffOn_trivializationOfSection hσ', contMDiffOn_trivializationOfSection_symm hσ'⟩

end TauCeti.AssociatedBundle

end
