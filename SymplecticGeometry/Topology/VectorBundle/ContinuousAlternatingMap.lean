/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Constructions
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Scalar extension and coefficient maps on bundles of continuous alternating maps

Mathlib makes the continuous alternating maps `E₁ x [⋀^ι]→L[𝕜] E₂ x` between two vector bundles
over `𝕜` a vector bundle over `𝕜`. When the target bundle `E₂` is also a vector bundle over a
larger field `𝕜'`, for instance the trivial bundle `ℂ` over `𝕜 = ℝ`, the maps form a vector
bundle over `𝕜'` too, for the action of `𝕜'` on the values
(`Bundle.ContinuousAlternatingMap.vectorBundleOfNormedAlgebra`): the trivializations of
Mathlib's atlas are `𝕜'`-linear, so Tau Ceti's `VectorBundle.ofLinear` applies. This instance
and its proof follow Tau Ceti's `Bundle.ContinuousLinearMap.vectorBundleOfNormedAlgebra`, its
analogue for bundles of continuous linear maps.

For the trivial target bundles `F` and `G`, composing the values with a continuous linear map
`L : F →L[𝕜] G` is a continuous map between the total spaces
(`Bundle.ContinuousAlternatingMap.continuous_compContinuousAlternatingMap_trivial`); for forms on
a manifold this is the change of coefficients of Tau Ceti's `TauCeti.RoughForm.mapCoeff`.
-/

public section

noncomputable section

open Bundle FiberBundle

namespace Bundle.ContinuousAlternatingMap

section ScalarExtension

variable {𝕜 𝕜' ι B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [Fintype ι] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜' F₂] [IsScalarTower 𝕜 𝕜' F₂]
  {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, Module 𝕜' (E₂ x)]
  [∀ x, IsScalarTower 𝕜 𝕜' (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, ContinuousConstSMul 𝕜' (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂] [VectorBundle 𝕜' F₂ E₂]

/-- Continuous alternating maps into a bundle admitting a scalar extension form a vector bundle
over the larger field, acting on their values. The source bundle is only over the smaller
field. -/
instance (priority := 50) vectorBundleOfNormedAlgebra :
    VectorBundle 𝕜' (F₁ [⋀^ι]→L[𝕜] F₂) (fun x ↦ E₁ x [⋀^ι]→L[𝕜] E₂ x) := by
  apply VectorBundle.ofLinear 𝕜 𝕜' (F₁ [⋀^ι]→L[𝕜] F₂) (fun x ↦ E₁ x [⋀^ι]→L[𝕜] E₂ x)
  intro e he
  obtain ⟨e', ⟨e₁, e₂, he₁, he₂, rfl⟩, rfl⟩ := he.out
  -- The atlas of the prebundle consists of exactly these induced trivializations.
  change (Trivialization.continuousAlternatingMap 𝕜 ι e₁ e₂).IsLinear 𝕜'
  refine ⟨fun b hb ↦ ⟨((Trivialization.continuousAlternatingMap 𝕜 ι e₁ e₂).linear 𝕜
    hb).map_add, fun c v ↦ ?_⟩⟩
  ext u
  simp only [Trivialization.continuousAlternatingMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.smul_apply]
  simpa only [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e₂ hb.2] using
    (e₂.linear 𝕜' hb.2).map_smul c (v (e₁.symmL 𝕜 b ∘ u))

end ScalarExtension

section Coefficients

variable {𝕜 ι B F₁ F G : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {E₁ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]

/-- Composing the values of continuous alternating maps into the trivial bundle `F` with a
continuous linear map `L : F →L[𝕜] G` is continuous between the total spaces of the bundles of
continuous alternating maps into `F` and into `G`. -/
theorem continuous_compContinuousAlternatingMap_trivial (L : F →L[𝕜] G) :
    Continuous fun z : TotalSpace (F₁ [⋀^ι]→L[𝕜] F) (fun x ↦ E₁ x [⋀^ι]→L[𝕜] Trivial B F x) ↦
      TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] G) (E := fun x ↦ E₁ x [⋀^ι]→L[𝕜] Trivial B G x) z.proj
        (L.compContinuousAlternatingMap z.snd) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  rw [continuousAt_continuousAlternatingMap_bundle]
  refine ⟨(continuous_proj _ _).continuousAt, ?_⟩
  have h := ((continuousAt_continuousAlternatingMap_bundle (F₁ := F₁) (F₂ := F)
    (E₁ := E₁) (E₂ := Trivial B F) (ι := ι) (𝕜 := 𝕜) (x₀ := z₀) fun z ↦ z).1 continuousAt_id).2
  refine ((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 F₁ F G ι L).continuous
    |>.continuousAt.comp h).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  ext v
  simp [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization]

end Coefficients

end Bundle.ContinuousAlternatingMap

end
