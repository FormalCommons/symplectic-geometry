/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.IntegralCurve.Interior

/-!
# Isomorphisms of Weinstein domains

For manifolds `W` and `W'` with boundary, modelled on the half-space `𝓡∂ (n + 1)`, a
diffeomorphism `Φ : W → W'` is an *isomorphism* from `(σ, Y, f)` on `W` to `(σ', Y', f')` on `W'`
when it carries one triple to the other: `Φ^* σ' = σ`, the pull-back of `Y'` along `Φ` is `Y`,
and `f' ∘ Φ = f`. Isomorphisms transport Weinstein domains: if `(σ', Y', f')` is a Weinstein
domain at level `c`, so is `(σ, Y, f)`.

## Main declarations

* `SymplecticGeometry.IsWeinsteinDomainIso`: the predicate that `Φ` carries `(σ, Y, f)` to
  `(σ', Y', f')`, with `SymplecticGeometry.isWeinsteinDomainIso_iff`.
* `SymplecticGeometry.IsWeinsteinDomainIso.refl`, `SymplecticGeometry.IsWeinsteinDomainIso.symm`
  and `SymplecticGeometry.IsWeinsteinDomainIso.trans`: the identity is an isomorphism, and the
  inverse and the composite of isomorphisms are isomorphisms.
* `SymplecticGeometry.IsWeinsteinDomain.of_iso`: a Weinstein domain pulls back along an
  isomorphism.

## Implementation notes

The strong filling pulls back by `SymplecticGeometry.IsStrongFilling.pullback`; the boundary and
the interior are preserved by Mathlib's `Diffeomorph.preimage_boundary` and
`Diffeomorph.preimage_interior`. On the charted interiors, `Φ` restricts to a diffeomorphism
`Diffeomorph.restrictInterior` with the same differential as `Φ`
(`Diffeomorph.mfderiv_restrictInterior`), which carries the restriction of `Y'` to the interior
(Tau Ceti's `ModelWithCorners.restrictInterior`) back to that of the pull-back of `Y'`. So
the function stays generalized Morse and the field gradient-like by
`SymplecticGeometry.IsGeneralizedMorse.comp_isLocalDiffeomorph` and `IsGradientLike.mpullback`.
This follows `SymplecticGeometry.IsWeinsteinStructure.pullback` for boundaryless manifolds.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Definition 1.8: a deformation of Weinstein domains is compared
  with the given domains at its ends by isomorphisms
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {n : ℕ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (n + 1)) W']
  [IsManifold (𝓡∂ (n + 1)) ∞ W']
  {W'' : Type*} [TopologicalSpace W''] [ChartedSpace (EuclideanHalfSpace (n + 1)) W'']
  [IsManifold (𝓡∂ (n + 1)) ∞ W'']

/-- A diffeomorphism `Φ : W → W'` of manifolds with boundary is an **isomorphism** from the form,
field and function `(σ, Y, f)` on `W` to `(σ', Y', f')` on `W'` when it pulls `σ'` back to `σ` and
`Y'` back to `Y`, the field `x ↦ (dΦ_x)⁻¹ (Y' (Φ x))`, and `f' ∘ Φ = f`. -/
structure IsWeinsteinDomainIso (Φ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W')
    (σ : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (f : W → ℝ)
    (σ' : SmoothTwoForm (𝓡∂ (n + 1)) W') (Y' : (x : W') → TangentSpace (𝓡∂ (n + 1)) x)
    (f' : W' → ℝ) : Prop where
  /-- The diffeomorphism pulls the form `σ'` back to `σ`. -/
  mpullback_form : SmoothForm.mpullback Φ Φ.contMDiff σ' = σ
  /-- The diffeomorphism pulls the field `Y'` back to `Y`. -/
  mpullback_field : VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ Y' = Y
  /-- The function `f'` composed with the diffeomorphism is `f`. -/
  comp_function : f' ∘ Φ = f

variable {Φ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W'} {Ψ : W' ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W''}
  {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {f : W → ℝ}
  {σ' : SmoothTwoForm (𝓡∂ (n + 1)) W'} {Y' : (x : W') → TangentSpace (𝓡∂ (n + 1)) x}
  {f' : W' → ℝ}
  {σ'' : SmoothTwoForm (𝓡∂ (n + 1)) W''} {Y'' : (x : W'') → TangentSpace (𝓡∂ (n + 1)) x}
  {f'' : W'' → ℝ}

/-- The conditions of `SymplecticGeometry.IsWeinsteinDomainIso`, as a conjunction. -/
theorem isWeinsteinDomainIso_iff :
    IsWeinsteinDomainIso Φ σ Y f σ' Y' f' ↔
      SmoothForm.mpullback Φ Φ.contMDiff σ' = σ ∧
        VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ Y' = Y ∧ f' ∘ Φ = f :=
  ⟨fun h ↦ ⟨h.mpullback_form, h.mpullback_field, h.comp_function⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsWeinsteinDomainIso

variable (σ Y f) in
/-- The identity of `W` is an isomorphism from `(σ, Y, f)` to itself. -/
theorem refl : IsWeinsteinDomainIso (Diffeomorph.refl (𝓡∂ (n + 1)) W ∞) σ Y f σ Y f where
  mpullback_form := SmoothForm.mpullback_refl σ
  mpullback_field := by rw [Diffeomorph.coe_refl, VectorField.mpullback_id]
  comp_function := by rw [Diffeomorph.coe_refl, Function.comp_id]

/-- The inverse of an isomorphism from `(σ, Y, f)` to `(σ', Y', f')` is an isomorphism from
`(σ', Y', f')` to `(σ, Y, f)`. -/
theorem symm (h : IsWeinsteinDomainIso Φ σ Y f σ' Y' f') :
    IsWeinsteinDomainIso Φ.symm σ' Y' f' σ Y f where
  mpullback_form := SmoothForm.mpullback_symm_eq_of_mpullback_eq h.mpullback_form
  mpullback_field := by
    rw [← h.mpullback_field, Diffeomorph.mpullback_symm_mpullback Φ (by simp)]
  comp_function := by
    rw [← h.comp_function]
    ext x
    simp

/-- The composite of an isomorphism `Φ` from `(σ, Y, f)` to `(σ', Y', f')` and an isomorphism `Ψ`
from `(σ', Y', f')` to `(σ'', Y'', f'')` is an isomorphism from `(σ, Y, f)` to `(σ'', Y'', f'')`.
-/
theorem trans (h : IsWeinsteinDomainIso Φ σ Y f σ' Y' f')
    (h' : IsWeinsteinDomainIso Ψ σ' Y' f' σ'' Y'' f'') :
    IsWeinsteinDomainIso (Φ.trans Ψ) σ Y f σ'' Y'' f'' where
  mpullback_form := by
    rw [SmoothForm.mpullback_trans, h'.mpullback_form, h.mpullback_form]
  mpullback_field := by
    rw [Diffeomorph.mpullback_trans Φ Ψ (by simp), h'.mpullback_field, h.mpullback_field]
  comp_function := by
    rw [Diffeomorph.coe_trans, ← Function.comp_assoc, h'.comp_function, h.comp_function]

end IsWeinsteinDomainIso

/-- **Weinstein domains pull back along isomorphisms.** If `(σ', Y', f')` is a Weinstein domain at
level `c` on `W'` and `Φ : W → W'` is an isomorphism from `(σ, Y, f)` to `(σ', Y', f')`, then
`(σ, Y, f)` is a Weinstein domain at level `c` on `W`. -/
theorem IsWeinsteinDomain.of_iso {c : ℝ} (hW : IsWeinsteinDomain σ' Y' f' c)
    (h : IsWeinsteinDomainIso Φ σ Y f σ' Y' f') : IsWeinsteinDomain σ Y f c := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hb (x : W) : x ∈ (𝓡∂ (n + 1)).boundary W ↔ Φ x ∈ (𝓡∂ (n + 1)).boundary W' := by
    rw [← Φ.preimage_boundary (by simp), mem_preimage]
  have hi (x : W) : x ∈ (𝓡∂ (n + 1)).interior W ↔ Φ x ∈ (𝓡∂ (n + 1)).interior W' := by
    rw [← Φ.preimage_interior (by simp), mem_preimage]
  -- The restriction `ψ` of `Φ` to the charted interiors, a local diffeomorphism.
  set ψ := Φ.restrictInterior
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ψ :=
    ψ.isLocalDiffeomorph
  have hfψ : (fun x : (𝓡∂ (n + 1)).interior W ↦ (f' ∘ Φ) x) =
      (fun y : (𝓡∂ (n + 1)).interior W' ↦ f' y) ∘ ψ := by
    ext x
    simp [ψ]
  refine ⟨by simpa using hW.isStrongFilling.pullback Φ, hW.contMDiff.comp Φ.contMDiff,
    fun x hx ↦ hW.eq_of_mem_boundary _ ((hb x).1 hx),
    fun x hx ↦ hW.lt_of_mem_interior _ ((hi x).1 hx), fun x hx ↦ ?_, ?_, ?_⟩
  · rw [VectorField.mvfderiv_comp_apply_mpullback ((hW.contMDiff _).mdifferentiableAt (by simp))
      (Φ.isInvertible_mfderiv (x := x) (by simp))]
    exact hW.mvfderiv_pos _ ((hb x).1 hx)
  · rw [hfψ]
    exact hW.isGeneralizedMorse.comp_isLocalDiffeomorph hψ
  · rw [hfψ]
    have hY : VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ψ ((𝓡∂ (n + 1)).restrictInterior Y') =
        fun x : (𝓡∂ (n + 1)).interior W ↦ (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ Y' x :
          EuclideanSpace ℝ (Fin (n + 1))) := by
      ext x : 1
      rw [VectorField.mpullback_apply, VectorField.mpullback_apply,
        Φ.mfderiv_restrictInterior (by simp)]
      rw [ModelWithCorners.restrictInterior_apply, Diffeomorph.coe_restrictInterior_apply]
      -- The two sides differ only in the tangent spaces they are typed in, those of the charted
      -- interior and those of `W'`: both are `ℝⁿ⁺¹`.
      rfl
    -- `IsWeinsteinDomain` states its gradient-like condition for `fun y ↦ Y' y`, not for the
    -- restriction `ModelWithCorners.restrictInterior`.
    have hR : (𝓡∂ (n + 1)).restrictInterior Y' =
        fun y : (𝓡∂ (n + 1)).interior W' ↦ (Y' y : EuclideanSpace ℝ (Fin (n + 1))) :=
      funext fun y ↦ ModelWithCorners.restrictInterior_apply (𝓡∂ (n + 1)) y
    rw [← hY, hR]
    exact hW.isGradientLike.mpullback hψ.contMDiff fun x ↦ (hψ x).isInvertible_mfderiv (by simp)

end SymplecticGeometry

end
