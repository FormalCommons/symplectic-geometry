/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

/-!
# Coordinate readings of fibrewise linear maps along a map

Tau Ceti's `TauCeti.Manifold.sectionCoord` reads a section along a map `γ : N → B` in the
trivialization of a vector bundle centred at a point `x`. A family of fibrewise linear maps
`A t : E₁ (γ t) →L[𝕜] E₂ (γ t)` is a section along `γ` of the bundle of continuous linear maps
`fun x ↦ E₁ x →L[𝕜] E₂ x`, so it has such a reading too, with values in `F₁ →L[𝕜] F₂`.

This file proves that the readings are compatible with evaluation: at a parameter `t` with
`γ t` in the base sets of the trivializations of `E₁` and `E₂` at `x`, the reading of `A`
applied to the reading of a section `W` along `γ` is the reading of `t ↦ A t (W t)`
(`TauCeti.Manifold.sectionCoord_clm_apply`). On those base sets, the reading of `A` is
Mathlib's `ContinuousLinearMap.inCoordinates`
(`TauCeti.Manifold.sectionCoord_clm_eq_inCoordinates`), since the trivialization of the hom
bundle is built from those of `E₁` and `E₂` (`hom_trivializationAt_apply`); this links the
readings to Mathlib's smoothness criteria for the hom bundle, such as `contMDiffAt_hom_bundle`.
-/

public section

open Bundle

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {E₁ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₂ : B → Type*}
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {N : Type*} (γ : N → B)

/-- **The reading of a family of linear maps is its expression in coordinates.** For fibrewise
linear maps `A t : E₁ (γ t) →L[𝕜] E₂ (γ t)`, if `γ t` lies in the base sets of the
trivializations of `E₁` and `E₂` at `x`, then the reading at `x` of `A`, a section of the hom
bundle along `γ`, is Mathlib's `ContinuousLinearMap.inCoordinates` of `A t` with respect to
those trivializations. -/
theorem sectionCoord_clm_eq_inCoordinates (A : ∀ t, E₁ (γ t) →L[𝕜] E₂ (γ t)) {x : B} {t : N}
    (h₁ : γ t ∈ (trivializationAt F₁ E₁ x).baseSet)
    (h₂ : γ t ∈ (trivializationAt F₂ E₂ x).baseSet) :
    sectionCoord 𝕜 (F := F₁ →L[𝕜] F₂) (V := fun x ↦ E₁ x →L[𝕜] E₂ x) γ A x t =
      ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x (γ t) x (γ t) (A t) := by
  have hmem : γ t ∈ (trivializationAt (F₁ →L[𝕜] F₂)
      (fun x ↦ E₁ x →L[𝕜] E₂ x) x).baseSet := by
    simpa using And.intro h₁ h₂
  rw [sectionCoord_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hmem]
  exact congrArg Prod.snd (hom_trivializationAt_apply (σ := RingHom.id 𝕜) (F₁ := F₁)
    (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x ⟨γ t, A t⟩)

/-- **Coordinate readings commute with evaluation.** For fibrewise linear maps
`A t : E₁ (γ t) →L[𝕜] E₂ (γ t)` and a section `W` of `E₁` along `γ`, if `γ t` lies in the base
sets of the trivializations of `E₁` and `E₂` at `x`, then the reading at `x` of `A`, a section
of the hom bundle along `γ`, applied to the reading of `W`, is the reading of
`t ↦ A t (W t)`. -/
theorem sectionCoord_clm_apply (A : ∀ t, E₁ (γ t) →L[𝕜] E₂ (γ t)) (W : ∀ t, E₁ (γ t))
    {x : B} {t : N} (h₁ : γ t ∈ (trivializationAt F₁ E₁ x).baseSet)
    (h₂ : γ t ∈ (trivializationAt F₂ E₂ x).baseSet) :
    sectionCoord 𝕜 (F := F₁ →L[𝕜] F₂) (V := fun x ↦ E₁ x →L[𝕜] E₂ x) γ A x t
        (sectionCoord 𝕜 (F := F₁) γ W x t) =
      sectionCoord 𝕜 (F := F₂) γ (fun t ↦ A t (W t)) x t := by
  rw [sectionCoord_clm_eq_inCoordinates γ A h₁ h₂, sectionCoord_apply, sectionCoord_apply,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_continuousLinearMapAt _ h₁]

end TauCeti.Manifold

end
