/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.IntegralCurve.Interior

/-!
# Isomorphisms and deformations of Weinstein domains

For manifolds `W` and `W'` with boundary, modelled on the half-space `𝓡∂ (n + 1)`, a
diffeomorphism `Φ : W → W'` is an *isomorphism* from `(σ, Y, f)` on `W` to `(σ', Y', f')` on `W'`
when it carries one triple to the other: `Φ^* σ' = σ`, the pull-back of `Y'` along `Φ` is `Y`,
and `f' ∘ Φ = f`. Isomorphisms transport Weinstein domains: if `(σ', Y', f')` is a Weinstein
domain at level `c`, so is `(σ, Y, f)`.

A *deformation of Weinstein domains* on `W` is a family `t ↦ (σ t, Y t, f t)`, `t ∈ [0, 1]`,
smooth in `(t, x)`, whose member at each time `t` is a Weinstein domain at a level `c t`. Since
`SymplecticGeometry.IsWeinsteinDomain` asks only that the function be generalized Morse on the
interior, the members may have birth–death critical points.

## Main declarations

* `SymplecticGeometry.IsWeinsteinDomainIso`: the predicate that `Φ` carries `(σ, Y, f)` to
  `(σ', Y', f')`, with `SymplecticGeometry.isWeinsteinDomainIso_iff`.
* `SymplecticGeometry.IsWeinsteinDomainIso.refl`, `SymplecticGeometry.IsWeinsteinDomainIso.symm`
  and `SymplecticGeometry.IsWeinsteinDomainIso.trans`: the identity is an isomorphism, and the
  inverse and the composite of isomorphisms are isomorphisms.
* `SymplecticGeometry.IsWeinsteinDomain.of_iso`: a Weinstein domain pulls back along an
  isomorphism.
* `SymplecticGeometry.IsWeinsteinDeformation`: the predicate that a family is a deformation of
  Weinstein domains, with `SymplecticGeometry.isWeinsteinDeformation_iff`.
* `SymplecticGeometry.IsWeinsteinDeformation.refl`,
  `SymplecticGeometry.IsWeinsteinDeformation.comp`, `SymplecticGeometry.IsWeinsteinDeformation.symm`
  and `SymplecticGeometry.IsWeinsteinDeformation.pullback`: the constant family of a Weinstein
  domain, a smooth reparametrization or the reversal of a deformation, and its pull-back along a
  diffeomorphism are deformations.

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

The proofs of `SymplecticGeometry.IsWeinsteinDeformation.refl`, `comp`, `symm` and `pullback`
adapt those of `SymplecticGeometry.IsWeinsteinHomotopy.refl`, `comp`, `symm` and `pullback`
(`Weinstein/Homotopy.lean`) from boundaryless manifolds to manifolds with boundary; the levels
need no smoothness, and a deformation has no condition at infinity. The members of a pull-back
are Weinstein domains by `SymplecticGeometry.IsWeinsteinDomain.of_iso`.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Definition 1.8: deformations of Weinstein domains, whose ends are
  compared with the given domains by isomorphisms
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

/-- A **deformation of Weinstein domains** on a manifold `W` with boundary is a family
`t ↦ (σ t, Y t, f t)`, `t ∈ [0, 1]`, of forms, fields and functions that depends smoothly on
`(t, x) ∈ [0, 1] × W`, such that each member `(σ t, Y t, f t)` is a Weinstein domain at the level
`c t`. -/
structure IsWeinsteinDeformation (σ : unitInterval → SmoothTwoForm (𝓡∂ (n + 1)) W)
    (Y : unitInterval → (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (f : unitInterval → W → ℝ)
    (c : unitInterval → ℝ) : Prop where
  /-- The forms are a smooth family. -/
  isSmoothFamily : IsSmoothFamily (𝓡∂ 1) σ
  /-- The fields are jointly smooth in the parameter and the point. -/
  contMDiff_field : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)).tangent ∞
    fun p : unitInterval × W ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle (𝓡∂ (n + 1)) W)
  /-- The functions are jointly smooth in the parameter and the point. -/
  contMDiff_function : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞
    fun p : unitInterval × W ↦ f p.1 p.2
  /-- Each member of the family is a Weinstein domain. -/
  isWeinsteinDomain (t : unitInterval) : IsWeinsteinDomain (σ t) (Y t) (f t) (c t)

section Deformation

variable {σ : unitInterval → SmoothTwoForm (𝓡∂ (n + 1)) W}
  {Y : unitInterval → (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {f : unitInterval → W → ℝ}
  {c : unitInterval → ℝ}

/-- The conditions of `SymplecticGeometry.IsWeinsteinDeformation`, as a conjunction. -/
theorem isWeinsteinDeformation_iff :
    IsWeinsteinDeformation σ Y f c ↔
      IsSmoothFamily (𝓡∂ 1) σ ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)).tangent ∞
        (fun p : unitInterval × W ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle (𝓡∂ (n + 1)) W)) ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ (fun p : unitInterval × W ↦ f p.1 p.2) ∧
      ∀ t, IsWeinsteinDomain (σ t) (Y t) (f t) (c t) :=
  ⟨fun h ↦ ⟨h.isSmoothFamily, h.contMDiff_field, h.contMDiff_function, h.isWeinsteinDomain⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

namespace IsWeinsteinDeformation

/-- **The constant deformation.** The constant family of a Weinstein domain at level `c` is a
deformation of Weinstein domains, at the constant level `c`. -/
protected theorem refl {σ : SmoothTwoForm (𝓡∂ (n + 1)) W}
    {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {f : W → ℝ} {c : ℝ}
    (hW : IsWeinsteinDomain σ Y f c) :
    IsWeinsteinDeformation (fun _ ↦ σ) (fun _ ↦ Y) (fun _ ↦ f) (fun _ ↦ c) :=
  ⟨isSmoothFamily_const σ, hW.isStrongFilling.isOutwardPointingField.contMDiff.comp contMDiff_snd,
    hW.contMDiff.comp contMDiff_snd, fun _ ↦ hW⟩

/-- **Reparametrizing a deformation.** Composing the parameter of a deformation of Weinstein
domains, and of its levels, with a smooth map `φ : [0, 1] → [0, 1]` gives a deformation of
Weinstein domains. -/
protected theorem comp (h : IsWeinsteinDeformation σ Y f c) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) :
    IsWeinsteinDeformation (fun t ↦ σ (φ t)) (fun t ↦ Y (φ t)) (fun t ↦ f (φ t))
      (fun t ↦ c (φ t)) := by
  have hφ' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) ((𝓡∂ 1).prod (𝓡∂ (n + 1))) ∞
      fun p : unitInterval × W ↦ (φ p.1, p.2) :=
    (hφ.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨h.isSmoothFamily.comp φ hφ, h.contMDiff_field.comp hφ', h.contMDiff_function.comp hφ',
    fun t ↦ h.isWeinsteinDomain (φ t)⟩

/-- **A deformation run backwards** is a deformation of Weinstein domains: reparametrize the
family and its levels by `t ↦ 1 - t`. -/
protected theorem symm (h : IsWeinsteinDeformation σ Y f c) :
    IsWeinsteinDeformation (fun t ↦ σ (unitInterval.symm t)) (fun t ↦ Y (unitInterval.symm t))
      (fun t ↦ f (unitInterval.symm t)) (fun t ↦ c (unitInterval.symm t)) :=
  h.comp _ unitInterval.contMDiff_symm

/-- **Deformations pull back along diffeomorphisms.** If `t ↦ (σ t, Y t, f t)` is a deformation
of Weinstein domains on `W`, at the levels `c t`, and `Φ : W' → W` is a diffeomorphism, then
`t ↦ (Φ^* σ t, Φ^* Y t, f t ∘ Φ)` is a deformation of Weinstein domains on `W'`, at the same
levels. Each member is a Weinstein domain by `SymplecticGeometry.IsWeinsteinDomain.of_iso`. -/
theorem pullback (h : IsWeinsteinDeformation σ Y f c)
    (Φ : W' ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W) :
    IsWeinsteinDeformation (fun t ↦ SmoothForm.mpullback Φ Φ.contMDiff (σ t))
      (fun t ↦ VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ (Y t)) (fun t ↦ f t ∘ Φ) c := by
  have hΦ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) ((𝓡∂ 1).prod (𝓡∂ (n + 1))) ∞
      fun p : unitInterval × W' ↦ (p.1, Φ p.2) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  -- The pulled-back field is the image of `Y t` under the tangent map of `Φ⁻¹`.
  have hfield : (fun p : unitInterval × W' ↦ (⟨p.2, VectorField.mpullback (𝓡∂ (n + 1))
      (𝓡∂ (n + 1)) Φ (Y p.1) p.2⟩ : TangentBundle (𝓡∂ (n + 1)) W')) =
      tangentMap (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ.symm ∘
        fun p : unitInterval × W' ↦ (⟨Φ p.2, Y p.1 (Φ p.2)⟩ : TangentBundle (𝓡∂ (n + 1)) W) :=
    funext fun p ↦ by
      rw [Function.comp_apply, Φ.tangentMap_symm_mk (by simp), VectorField.mpullback_apply]
  refine ⟨h.isSmoothFamily.mpullback Φ Φ.contMDiff, ?_, h.contMDiff_function.comp hΦ,
    fun t ↦ (h.isWeinsteinDomain t).of_iso ⟨rfl, rfl, rfl⟩⟩
  rw [hfield]
  exact (Φ.symm.contMDiff.contMDiff_tangentMap le_rfl).comp (h.contMDiff_field.comp hΦ)

end IsWeinsteinDeformation

end Deformation

end SymplecticGeometry

end
