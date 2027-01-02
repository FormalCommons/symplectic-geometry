/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.Icc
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

Two triples on compact manifolds `W₀` and `W₁` are *deformation equivalent* Weinstein domains when
a deformation of Weinstein domains, on a third compact manifold, has ends isomorphic to them. This
relation is reflexive on Weinstein domains, symmetric and transitive.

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
* `SymplecticGeometry.IsWeinsteinDeformation.trans`: two deformations that meet concatenate, by
  `SymplecticGeometry.collaredConcat`, to a deformation.
* `SymplecticGeometry.WeinsteinDeformationEquivalent`: deformation equivalence of Weinstein
  domains, with `SymplecticGeometry.weinsteinDeformationEquivalent_def` and the theorems
  `SymplecticGeometry.WeinsteinDeformationEquivalent.refl`, `symm` and `trans`.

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
need no smoothness, and a deformation has no condition at infinity. The pulled-back fields
stay jointly smooth by `Diffeomorph.contMDiff_family_mpullback`. The members of a pull-back
are Weinstein domains by `SymplecticGeometry.IsWeinsteinDomain.of_iso`.

The concatenation `SymplecticGeometry.IsWeinsteinDeformation.trans` adapts
`SymplecticGeometry.IsWeinsteinHomotopy.trans`, without the regular barriers. Its time maps are
Tau Ceti's collared halves, stationary near the seam, so the concatenated family stays smooth
without a further reparametrization. For `SymplecticGeometry.WeinsteinDeformationEquivalent.trans`
the second deformation is pulled back to the manifold of the first along the composite of the
isomorphisms at the common end; it then starts exactly where the first ends, and no connecting
segment is needed. `symm` pulls the deformation back to `W₁`, so that the manifold stays in the
universe of the first triple.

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
        (𝓡∂ (n + 1)).restrictInterior (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ Y') := by
      ext x : 1
      rw [ModelWithCorners.restrictInterior_apply, VectorField.mpullback_apply,
        VectorField.mpullback_apply, Φ.mfderiv_restrictInterior (by simp),
        ModelWithCorners.restrictInterior_apply, Diffeomorph.coe_restrictInterior_apply]
      -- The two sides differ only in the tangent spaces they are typed in, those of the charted
      -- interior and those of `W'`: both are `ℝⁿ⁺¹`.
      rfl
    rw [← hY]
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
levels. -/
theorem pullback (h : IsWeinsteinDeformation σ Y f c)
    (Φ : W' ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W) :
    IsWeinsteinDeformation (fun t ↦ SmoothForm.mpullback Φ Φ.contMDiff (σ t))
      (fun t ↦ VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ (Y t)) (fun t ↦ f t ∘ Φ) c := by
  have hΦ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) ((𝓡∂ 1).prod (𝓡∂ (n + 1))) ∞
      fun p : unitInterval × W' ↦ (p.1, Φ p.2) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  exact ⟨h.isSmoothFamily.mpullback Φ Φ.contMDiff,
    Φ.contMDiff_family_mpullback h.contMDiff_field le_rfl, h.contMDiff_function.comp hΦ,
    fun t ↦ (h.isWeinsteinDomain t).of_iso ⟨rfl, rfl, rfl⟩⟩

/-- **Concatenation of deformations.** Two deformations of Weinstein domains on `W`, the second
starting where the first ends, concatenate to a deformation
`t ↦ (collaredConcat σ σ' t, collaredConcat Y Y' t, collaredConcat f f' t)`, at the levels
`collaredConcat c c'`. The levels need not agree at the seam. -/
protected theorem trans {σ' : unitInterval → SmoothTwoForm (𝓡∂ (n + 1)) W}
    {Y' : unitInterval → (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {f' : unitInterval → W → ℝ}
    {c' : unitInterval → ℝ} (h : IsWeinsteinDeformation σ Y f c)
    (h' : IsWeinsteinDeformation σ' Y' f' c') (hσ : σ 1 = σ' 0) (hY : Y 1 = Y' 0)
    (hf : f 1 = f' 0) :
    IsWeinsteinDeformation (collaredConcat σ σ') (collaredConcat Y Y') (collaredConcat f f')
      (collaredConcat c c') where
  isSmoothFamily := h.isSmoothFamily.glue_collaredHalves h'.isSmoothFamily hσ
  contMDiff_field := by
    refine (h.contMDiff_field.glue_collaredHalves_left h'.contMDiff_field
      (fun x ↦ by rw [hY]) le_rfl).congr fun p ↦ ?_
    exact apply_collaredConcat (fun Z ↦ (⟨p.2, Z p.2⟩ : TangentBundle (𝓡∂ (n + 1)) W)) Y Y' p.1
  contMDiff_function := by
    refine (h.contMDiff_function.glue_collaredHalves_left h'.contMDiff_function
      (fun x ↦ by rw [hf]) le_rfl).congr fun p ↦ ?_
    exact apply_collaredConcat (fun g ↦ g p.2) f f' p.1
  isWeinsteinDomain t := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [h.isWeinsteinDomain _, h'.isWeinsteinDomain _]

end IsWeinsteinDeformation

end Deformation

section Equivalent

universe u v w

variable {W₀ : Type u} [TopologicalSpace W₀] [ChartedSpace (EuclideanHalfSpace (n + 1)) W₀]
  [IsManifold (𝓡∂ (n + 1)) ∞ W₀]
  {W₁ : Type v} [TopologicalSpace W₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) W₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ W₁]
  {W₂ : Type w} [TopologicalSpace W₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) W₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ W₂]

/-- Two triples `(σ₀, Y₀, f₀)` at level `c₀` on `W₀` and `(σ₁, Y₁, f₁)` at level `c₁` on `W₁`,
manifolds with boundary of the same dimension, are **deformation equivalent** Weinstein domains
when some compact manifold `W`, in the universe of `W₀`, carries a deformation of Weinstein
domains `t ↦ (σ t, Y t, f t)` at levels `c t` whose member at `t = 0` is carried to
`(σ₀, Y₀, f₀)` by an isomorphism `W → W₀`, with `c 0 = c₀`, and whose member at `t = 1` is
carried to `(σ₁, Y₁, f₁)` by an isomorphism `W → W₁`, with `c 1 = c₁`. -/
def WeinsteinDeformationEquivalent (σ₀ : SmoothTwoForm (𝓡∂ (n + 1)) W₀)
    (Y₀ : (x : W₀) → TangentSpace (𝓡∂ (n + 1)) x) (f₀ : W₀ → ℝ) (c₀ : ℝ)
    (σ₁ : SmoothTwoForm (𝓡∂ (n + 1)) W₁) (Y₁ : (x : W₁) → TangentSpace (𝓡∂ (n + 1)) x)
    (f₁ : W₁ → ℝ) (c₁ : ℝ) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
    (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
    (σ : unitInterval → SmoothTwoForm (𝓡∂ (n + 1)) W)
    (Y : unitInterval → (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (f : unitInterval → W → ℝ)
    (c : unitInterval → ℝ) (Φ₀ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W₀)
    (Φ₁ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W₁),
    IsWeinsteinDeformation σ Y f c ∧ IsWeinsteinDomainIso Φ₀ (σ 0) (Y 0) (f 0) σ₀ Y₀ f₀ ∧
      c 0 = c₀ ∧ IsWeinsteinDomainIso Φ₁ (σ 1) (Y 1) (f 1) σ₁ Y₁ f₁ ∧ c 1 = c₁

variable {σ₀ : SmoothTwoForm (𝓡∂ (n + 1)) W₀} {Y₀ : (x : W₀) → TangentSpace (𝓡∂ (n + 1)) x}
  {f₀ : W₀ → ℝ} {c₀ : ℝ}
  {σ₁ : SmoothTwoForm (𝓡∂ (n + 1)) W₁} {Y₁ : (x : W₁) → TangentSpace (𝓡∂ (n + 1)) x}
  {f₁ : W₁ → ℝ} {c₁ : ℝ}
  {σ₂ : SmoothTwoForm (𝓡∂ (n + 1)) W₂} {Y₂ : (x : W₂) → TangentSpace (𝓡∂ (n + 1)) x}
  {f₂ : W₂ → ℝ} {c₂ : ℝ}

/-- The definition of `SymplecticGeometry.WeinsteinDeformationEquivalent`, unfolded. -/
theorem weinsteinDeformationEquivalent_def :
    WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁ ↔
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
        (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
        (σ : unitInterval → SmoothTwoForm (𝓡∂ (n + 1)) W)
        (Y : unitInterval → (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (f : unitInterval → W → ℝ)
        (c : unitInterval → ℝ) (Φ₀ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W₀)
        (Φ₁ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W₁),
        IsWeinsteinDeformation σ Y f c ∧ IsWeinsteinDomainIso Φ₀ (σ 0) (Y 0) (f 0) σ₀ Y₀ f₀ ∧
          c 0 = c₀ ∧ IsWeinsteinDomainIso Φ₁ (σ 1) (Y 1) (f 1) σ₁ Y₁ f₁ ∧ c 1 = c₁ :=
  Iff.rfl

namespace WeinsteinDeformationEquivalent

/-- The first of two deformation equivalent triples is a Weinstein domain. -/
theorem isWeinsteinDomain_left (h : WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁) :
    IsWeinsteinDomain σ₀ Y₀ f₀ c₀ := by
  obtain ⟨W, _, _, _, _, σ, Y, f, c, Φ₀, Φ₁, hD, h₀, rfl, -⟩ := h
  exact (hD.isWeinsteinDomain 0).of_iso h₀.symm

/-- The second of two deformation equivalent triples is a Weinstein domain. -/
theorem isWeinsteinDomain_right (h : WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁) :
    IsWeinsteinDomain σ₁ Y₁ f₁ c₁ := by
  obtain ⟨W, _, _, _, _, σ, Y, f, c, Φ₀, Φ₁, hD, -, -, h₁, rfl⟩ := h
  exact (hD.isWeinsteinDomain 1).of_iso h₁.symm

/-- The manifold of the first of two deformation equivalent triples is compact. -/
theorem compactSpace_left (h : WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁) :
    CompactSpace W₀ := by
  obtain ⟨W, _, _, _, _, σ, Y, f, c, Φ₀, -⟩ := h
  exact Φ₀.toHomeomorph.compactSpace

/-- The manifold of the second of two deformation equivalent triples is compact. -/
theorem compactSpace_right (h : WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁) :
    CompactSpace W₁ := by
  obtain ⟨W, _, _, _, _, σ, Y, f, c, Φ₀, Φ₁, -⟩ := h
  exact Φ₁.toHomeomorph.compactSpace

/-- **Reflexivity.** A Weinstein domain on a compact manifold is deformation equivalent to
itself, by its constant deformation. -/
protected theorem refl [CompactSpace W₀] (hW : IsWeinsteinDomain σ₀ Y₀ f₀ c₀) :
    WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₀ Y₀ f₀ c₀ :=
  ⟨W₀, _, _, _, ‹_›, _, _, _, _, Diffeomorph.refl _ W₀ ∞, Diffeomorph.refl _ W₀ ∞,
    IsWeinsteinDeformation.refl hW, IsWeinsteinDomainIso.refl σ₀ Y₀ f₀, rfl,
    IsWeinsteinDomainIso.refl σ₀ Y₀ f₀, rfl⟩

/-- **Symmetry.** Deformation equivalence of Weinstein domains is symmetric: pull the deformation
back to `W₁` and run it backwards. -/
protected theorem symm (h : WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁) :
    WeinsteinDeformationEquivalent σ₁ Y₁ f₁ c₁ σ₀ Y₀ f₀ c₀ := by
  obtain ⟨W, _, _, _, _, σ, Y, f, c, Φ₀, Φ₁, hD, h₀, rfl, h₁, rfl⟩ := h
  have : CompactSpace W₁ := Φ₁.toHomeomorph.compactSpace
  refine ⟨W₁, _, _, _, ‹_›, _, _, _, _, Φ₁.symm.trans Φ₁, Φ₁.symm.trans Φ₀,
    (hD.pullback Φ₁.symm).symm, ?_, by rw [unitInterval.symm_zero], ?_,
    by rw [unitInterval.symm_one]⟩
  · rw [unitInterval.symm_zero]
    exact IsWeinsteinDomainIso.trans ⟨rfl, rfl, rfl⟩ h₁
  · rw [unitInterval.symm_one]
    exact IsWeinsteinDomainIso.trans ⟨rfl, rfl, rfl⟩ h₀

/-- **Transitivity.** Deformation equivalence of Weinstein domains is transitive: pull the second
deformation back along the composite of the isomorphisms at the common end, so that it starts
where the first deformation ends, and concatenate the two by `SymplecticGeometry.collaredConcat`.
-/
protected theorem trans (h : WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₁ Y₁ f₁ c₁)
    (h' : WeinsteinDeformationEquivalent σ₁ Y₁ f₁ c₁ σ₂ Y₂ f₂ c₂) :
    WeinsteinDeformationEquivalent σ₀ Y₀ f₀ c₀ σ₂ Y₂ f₂ c₂ := by
  obtain ⟨W, _, _, _, _, σ, Y, f, c, Φ₀, Φ₁, hD, h₀, rfl, h₁, -⟩ := h
  obtain ⟨W', _, _, _, _, σ', Y', f', c', Ψ₁, Ψ₂, hD', h₁', -, h₂', rfl⟩ := h'
  -- The isomorphism `Θ` from the end of the first deformation to the start of the second.
  have hΘ : IsWeinsteinDomainIso (Φ₁.trans Ψ₁.symm) (σ 1) (Y 1) (f 1) (σ' 0) (Y' 0) (f' 0) :=
    h₁.trans h₁'.symm
  refine ⟨W, _, _, _, ‹_›, _, _, _, _, Φ₀, (Φ₁.trans Ψ₁.symm).trans Ψ₂,
    hD.trans (hD'.pullback (Φ₁.trans Ψ₁.symm)) hΘ.mpullback_form.symm hΘ.mpullback_field.symm
      hΘ.comp_function.symm, ?_, collaredConcat_zero c _, ?_, collaredConcat_one _ c'⟩
  · rw [collaredConcat_zero, collaredConcat_zero, collaredConcat_zero]
    exact h₀
  · rw [collaredConcat_one, collaredConcat_one, collaredConcat_one]
    exact IsWeinsteinDomainIso.trans ⟨rfl, rfl, rfl⟩ h₂'

end WeinsteinDeformationEquivalent

end Equivalent

end SymplecticGeometry

end
