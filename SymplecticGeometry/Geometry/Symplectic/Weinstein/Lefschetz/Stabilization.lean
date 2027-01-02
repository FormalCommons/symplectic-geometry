/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Prod
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Rescale
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior
import TauCeti.Analysis.Calculus.Morse.NormSq
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.Prod

/-!
# The stabilization of an abstract Weinstein Lefschetz fibration

Let `(ω₀, X₀, f₀)` be the Weinstein fibre of an abstract Weinstein Lefschetz fibration, on a
boundaryless manifold `M₀` of dimension `2 k`. On `M₀ × ℂ` it gives the Weinstein structure

  `(ω₀ ⊕ 2 dx ∧ dy, X₀ + z / 2, f₀ + |z|²)`,

the product (`SymplecticGeometry.IsWeinsteinStructure.prod`) of the fibre with the radial
Weinstein structure of the plane. Its sublevel `W = {f₀ + |z|² ≤ 0}` is a compact Weinstein
domain of dimension `2 (k + 1)`, with a Morse function on its interior: this is the domain to
which the total space of the fibration attaches its critical handles (Giroux–Pardon, §6).

The plane carries the form `2 dx ∧ dy` (`SymplecticGeometry.stdPlaneForm`, twice Tau Ceti's
`TauCeti.stdComplexSymplecticForm`), the field `z / 2` and the function `|z|²`, so that the
Liouville form `ι_{z/2} (2 dx ∧ dy)` is `r² dθ`; on the circle of radius `√N` it is `N dθ`
(`SymplecticGeometry.stdPlaneForm_smul_mul_I`, `SymplecticGeometry.stdPlaneForm_circle`).

The product `M₀ × ℂ` is read in the product charts with values in `E × ℂ`
(`TauCeti.chartedSpaceProd` and `TauCeti.isManifold_chartedSpaceProd`, local instances), as in
`Weinstein/Prod.lean`.

## Main definitions

* `SymplecticGeometry.stdPlaneForm`: the form `2 dx ∧ dy` on `ℂ`.
* `SymplecticGeometry.LefschetzStabilization.form`,
  `SymplecticGeometry.LefschetzStabilization.field`,
  `SymplecticGeometry.LefschetzStabilization.function`: the form `ω₀ ⊕ 2 dx ∧ dy`, the field
  `(X₀, z / 2)` and the function `f₀ + |z|²` on `M₀ × ℂ`.

## Main results

* `SymplecticGeometry.isWeinsteinStructure_stdPlane`: the radial Weinstein structure of the
  plane.
* `SymplecticGeometry.IsWeinsteinStructure.lefschetzStabilization`: the stabilization of a
  Weinstein structure is a Weinstein structure.
* `SymplecticGeometry.LefschetzStabilization.isMorse_function` and
  `SymplecticGeometry.LefschetzStabilization.criticalPoints_function`: `f₀ + |z|²` is Morse when
  `f₀` is, and its critical points are the points `(p, 0)` with `p` critical for `f₀`.
* `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration.isRegularValue_stabilization_zero`:
  `0` is a regular value of the stabilized function.
* `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration.isWeinsteinDomain_stabilization`:
  the sublevel `{f₀ + |z|² ≤ 0}` is a compact Weinstein domain over `𝓡∂ (2 * k + 1 + 1)`, with a
  Morse function on its interior.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §6 (the stabilization `W₀ × ℂ` and its sublevel).
-/

public section

open Set TauCeti TauCeti.Manifold Complex
open scoped Manifold ComplexConjugate ContDiff

namespace SymplecticGeometry

/-! ### The plane -/

section Plane

/-- The symplectic form `2 dx ∧ dy` on `ℂ`, twice the standard area form
`TauCeti.stdComplexSymplecticForm`: `(u, v) ↦ 2 Im (conj u v)`. -/
noncomputable def stdPlaneForm : SymplecticForm ℂ :=
  stdComplexSymplecticForm.rescale 2 two_ne_zero

/-- The form `2 dx ∧ dy` in coordinates. -/
theorem stdPlaneForm_apply (u v : ℂ) : stdPlaneForm u v = 2 * (u.re * v.im - u.im * v.re) := by
  rw [stdPlaneForm, SymplecticForm.rescale_apply, stdComplexSymplecticForm_apply]

/-- The form `2 dx ∧ dy` is `(u, v) ↦ 2 Im (conj u v)`. -/
theorem stdPlaneForm_eq_im_conj_mul (u v : ℂ) : stdPlaneForm u v = 2 * (conj u * v).im := by
  rw [stdPlaneForm, SymplecticForm.rescale_apply, stdComplexSymplecticForm_eq_im_conj_mul]

/-- **The radial Weinstein structure of the plane.** The constant form `2 dx ∧ dy`, the field
`z ↦ z / 2` and the function `z ↦ |z|²` form a Weinstein structure on `ℂ`. -/
theorem isWeinsteinStructure_stdPlane :
    IsWeinsteinStructure stdPlaneForm.constSmooth (fun z : ℂ ↦ (2⁻¹ : ℝ) • z)
      (fun z ↦ ‖z‖ ^ 2) :=
  isWeinsteinStructure_constSmooth_norm_sq stdPlaneForm

/-- The Liouville form `ι_{z/2} (2 dx ∧ dy)` of the plane, on the tangent vector `i z` of the
rotation at `z`, is `|z|²`: the Liouville form is `r² dθ`. -/
theorem stdPlaneForm_smul_mul_I (z : ℂ) : stdPlaneForm ((2⁻¹ : ℝ) • z) (z * I) = ‖z‖ ^ 2 := by
  have h := stdComplexSymplecticForm_apply_ofComplexModule z
  rw [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, mul_comm,
    Complex.normSq_eq_norm_sq] at h
  have hs : stdComplexSymplecticForm ((2⁻¹ : ℝ) • z) (z * I) =
      2⁻¹ * stdComplexSymplecticForm z (z * I) :=
    LinearMap.map_smul₂ stdComplexSymplecticForm.toBilinForm _ _ _
  rw [stdPlaneForm, SymplecticForm.rescale_apply, hs, h]
  ring

/-- **The Liouville form on a circle.** Along the circle `t ↦ √N e^{it}` of radius `√N`, for
`N ≥ 0`, the Liouville form `ι_{z/2} (2 dx ∧ dy)` of the plane takes the value `N` on the
velocity of the circle: it pulls back to `N dt`. -/
theorem stdPlaneForm_circle {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    stdPlaneForm ((2⁻¹ : ℝ) • ((√N : ℂ) * exp (t * I)))
      (deriv (fun s : ℝ ↦ (√N : ℂ) * exp (s * I)) t) = N := by
  have hd : deriv (fun s : ℝ ↦ (√N : ℂ) * exp (s * I)) t = (√N : ℂ) * exp (t * I) * I := by
    have := (((hasDerivAt_id (t : ℂ)).mul_const I).cexp.comp_ofReal (z := t)).const_mul (√N : ℂ)
    simp only [id, one_mul] at this
    rw [this.deriv, mul_assoc]
  rw [hd, stdPlaneForm_smul_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg N),
    Real.sq_sqrt hN]

end Plane

/-! ### The stabilized structure -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E M₀] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace LefschetzStabilization

/-- The form `ω₀ ⊕ 2 dx ∧ dy` on `M₀ × ℂ`: the product form `pr₁^* ω₀ + pr₂^* (2 dx ∧ dy)`,
over the model `𝓘(ℝ, E × ℂ)`. -/
noncomputable def form (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀) : SmoothTwoForm 𝓘(ℝ, E × ℂ) (M₀ × ℂ) :=
  ω₀.prodSelf stdPlaneForm.constSmooth

/-- The field `(X₀, z / 2)` on `M₀ × ℂ`. -/
noncomputable def field (X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x) :
    (p : M₀ × ℂ) → TangentSpace 𝓘(ℝ, E × ℂ) p :=
  prodVectorField (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, ℂ)) X₀ fun z : ℂ ↦ (2⁻¹ : ℝ) • z

/-- The function `f₀ + |z|²` on `M₀ × ℂ`. -/
noncomputable def function (f₀ : M₀ → ℝ) : M₀ × ℂ → ℝ :=
  f₀ ∘ Prod.fst + (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ Prod.snd

omit [FiniteDimensional ℝ E] in
/-- The form `ω₀ ⊕ 2 dx ∧ dy` on pairs of tangent vectors:
`((a, c), (b, d)) ↦ ω₀(a, b) + 2 Im (conj c d)`. -/
theorem eval₂_form_mk (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀) (p : M₀ × ℂ)
    (a b : TangentSpace 𝓘(ℝ, E) p.1) (c d : ℂ) :
    (form ω₀).eval₂ p (a, c) (b, d) = ω₀.eval₂ p.1 a b + stdPlaneForm c d :=
  (SmoothTwoForm.eval₂_prodSelf_mk ω₀ _ p a b c d).trans
    (congrArg _ (SymplecticForm.constSmooth_apply _ _ _ _))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
@[simp]
theorem field_apply (X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x) (p : M₀ × ℂ) :
    field X₀ p = (X₀ p.1, (2⁻¹ : ℝ) • p.2) :=
  Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

omit [TopologicalSpace M₀] in
@[simp]
theorem function_apply (f₀ : M₀ → ℝ) (p : M₀ × ℂ) : function f₀ p = f₀ p.1 + ‖p.2‖ ^ 2 :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
/-- The function `f₀ + |z|²` is Morse when `f₀` is. -/
theorem isMorse_function {f₀ : M₀ → ℝ} (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    IsMorse 𝓘(ℝ, E × ℂ) (function f₀) :=
  hf₀.comp_fst_add_comp_snd_chartedSpaceProd isMorse_modelSpace_norm_sq

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
/-- The critical points of `f₀ + |z|²` are the points `(p, 0)` with `p` a critical point of
`f₀`. -/
theorem criticalPoints_function {f₀ : M₀ → ℝ} (hf₀ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₀) :
    criticalPoints 𝓘(ℝ, E × ℂ) (function f₀) = criticalPoints 𝓘(ℝ, E) f₀ ×ˢ {0} := by
  rw [function, criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd hf₀
    ((contDiff_norm_sq ℝ (n := ∞)).contMDiff.mdifferentiable (by simp))]
  congr 1
  ext z
  rw [mem_criticalPoints_iff_fderiv_eq_zero, fderiv_norm_sq_eq_zero_iff, mem_singleton_iff]

/-- The model `ℝ²ᵏ × ℂ` of the stabilization of a fibre of dimension `2 k` has dimension
`2 k + 2`. -/
theorem finrank_model (k : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k)) × ℂ) = 2 * k + 1 + 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex]

end LefschetzStabilization

open LefschetzStabilization in
/-- **The stabilization is a Weinstein structure.** If `(ω₀, X₀, f₀)` is a Weinstein structure
on `M₀`, then `(ω₀ ⊕ 2 dx ∧ dy, (X₀, z / 2), f₀ + |z|²)` is one on `M₀ × ℂ`. -/
theorem IsWeinsteinStructure.lefschetzStabilization {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀}
    {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M₀ → ℝ}
    (hW : IsWeinsteinStructure ω₀ X₀ f₀) :
    IsWeinsteinStructure (form ω₀) (field X₀) (function f₀) :=
  hW.prod isWeinsteinStructure_stdPlane isMorse_modelSpace_norm_sq

/-! ### The stabilization of an abstract fibration -/

namespace IsAbstractWeinsteinLefschetzFibration

open LefschetzStabilization

variable {k m : ℕ} {M₀ : Type*} [TopologicalSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M₀]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) (⊤ : ℕ∞) M₀]
  {ω₀ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) M₀}
  {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) x} {f₀ : M₀ → ℝ}
  {L : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀}

/-- The level `0` is a regular value of the stabilized function `f₀ + |z|²`: its critical points
`(p, 0)` have the value `f₀ p < 0`. -/
theorem isRegularValue_stabilization_zero
    (hF : IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L) :
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k)) × ℂ) 𝓘(ℝ) (function f₀) 0 := by
  rw [isRegularValue_iff_notMem_image_criticalPoints, criticalPoints_function
    (hF.isWeinsteinStructure.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))]
  rintro ⟨p, ⟨hp, hp0⟩, h⟩
  rw [mem_singleton_iff] at hp0
  rw [function_apply, hp0, norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact (hF.lt_zero_of_mem_criticalPoints _ hp).ne h

/-- **The stabilized domain.** For an abstract Weinstein Lefschetz fibration with fibre
`(ω₀, X₀, f₀)` on `M₀` of dimension `2 k`, the sublevel `W = {f₀ + |z|² ≤ 0}` of `M₀ × ℂ`, a
manifold with boundary for Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` at the
regular value `0`, is a compact space and, with the pull-backs of `ω₀ ⊕ 2 dx ∧ dy` and of
`(X₀, z / 2)` along the inclusion, the restriction of `f₀ + |z|²` and the level `0`, a Weinstein
domain of dimension `2 (k + 1)`; and `f₀ + |z|²` is Morse on the interior of `W`. -/
theorem isWeinsteinDomain_stabilization
    (hF : IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L) :
    letI := scalarRegularSublevelChartedSpace
      (hF.isWeinsteinStructure.lefschetzStabilization.isGeneralizedMorse.contMDiff.of_le
        (by simp))
      hF.isRegularValue_stabilization_zero (finrank_model k)
    haveI := isManifold_scalarRegularSublevel hF.isRegularValue_stabilization_zero
      (finrank_model k) (by simp)
      hF.isWeinsteinStructure.lefschetzStabilization.isGeneralizedMorse.contMDiff
    CompactSpace {p | function f₀ p ≤ 0} ∧
      IsWeinsteinDomain
        (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
          hF.isRegularValue_stabilization_zero (finrank_model k) (by simp)
          hF.isWeinsteinStructure.lefschetzStabilization.isGeneralizedMorse.contMDiff)
          (form ω₀))
        (VectorField.mpullback (𝓡∂ (2 * k + 1 + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k)) × ℂ) Subtype.val (field X₀))
        (fun p : {p | function f₀ p ≤ 0} ↦ function f₀ p) 0 ∧
      IsMorse (𝓡 (2 * k + 1 + 1))
        (fun p : (𝓡∂ (2 * k + 1 + 1)).interior {p | function f₀ p ≤ 0} ↦ function f₀ p) :=
  ⟨hF.isWeinsteinStructure.lefschetzStabilization.compactSpace_sublevel 0,
    hF.isWeinsteinStructure.lefschetzStabilization.isWeinsteinDomain_scalarRegularSublevel _
      hF.isRegularValue_stabilization_zero,
    (isMorse_function hF.isMorse).comp_isLocalDiffeomorph
      (isLocalDiffeomorph_coe_interior_scalarRegularSublevel hF.isRegularValue_stabilization_zero
        (finrank_model k) (by simp)
        hF.isWeinsteinStructure.lefschetzStabilization.isGeneralizedMorse.contMDiff)⟩

end IsAbstractWeinsteinLefschetzFibration

end SymplecticGeometry

end
