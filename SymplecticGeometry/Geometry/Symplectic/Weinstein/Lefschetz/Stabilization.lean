/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Rescale
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Flow
public import TauCeti.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Geometry.Manifold.Morse.Examples.Bowl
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
Liouville form `ι_{z/2} (2 dx ∧ dy)` is `r² dθ`; on the circle `circleMap 0 √N` of radius
`√N` it is `N dθ` (`SymplecticGeometry.stdPlaneForm_smul_mul_I`,
`SymplecticGeometry.stdPlaneForm_circle`, by Mathlib's `deriv_circleMap`).

When the critical points of `f₀` lie in `{f₀ < 0}`, so do those of `f₀ + |z|²`, and the map
`SymplecticGeometry.LefschetzStabilization.flowDown` follows the orbit of each point of
`{f₀ + |z|² ≥ 0}` back to the level `{f₀ + |z|² = 0}`. It is built on the library's backward map
to a lower level (`SymplecticGeometry.IsWeinsteinStructure.exists_nonpos_flow_apply_eq`, in
`Weinstein/Handle/AttachingSphere/Basic.lean`), applied on the bands `{0 ≤ f₀ + |z|² < c}`,
which contain no critical point: the backward orbit reaches the level since these bands are
compact. It is smooth where the orbit meets the level, by the implicit function theorem at the
regular value `0`, in the form of
`SymplecticGeometry.IsWeinsteinStructure.contMDiffOn_flow_levelCrossingTime_of_isRegularValue`;
and, as a time change along the Liouville flow, it pulls the Liouville form back to `e^τ` times
itself (`SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_timeChange_apply`), so that it
carries maps along which the Liouville form vanishes to maps with the same property.

The product `M₀ × ℂ` is read in the product charts with values in `E × ℂ`
(`TauCeti.chartedSpaceProd` and `TauCeti.isManifold_chartedSpaceProd`, local instances), as in
`Weinstein/Prod.lean`.

The Legendrian lift of a vanishing cycle `L : Sᵏ → M₀` with primitive `h` (`L^*λ₀ = dh`) is the
map `u ↦ (L u, √N e^{i (2πj/m - h u / N)})` into the circle bundle of radius `√N` over the
fibre. Along it the plane's Liouville form `N dθ` pulls back to `-dh`, cancelling `L^*λ₀`, so
the Liouville form of the stabilization vanishes on it. The lifts are stated for any map from a
manifold `S` modelled on a normed space, which covers the spheres `Sᵏ`, also for `k = 0`.

## Main definitions

* `SymplecticGeometry.stdPlaneForm`: the form `2 dx ∧ dy` on `ℂ`.
* `SymplecticGeometry.LefschetzStabilization.form`,
  `SymplecticGeometry.LefschetzStabilization.field`,
  `SymplecticGeometry.LefschetzStabilization.function`: the form `ω₀ ⊕ 2 dx ∧ dy`, the field
  `(X₀, z / 2)` and the function `f₀ + |z|²` on `M₀ × ℂ`.
* `SymplecticGeometry.LefschetzStabilization.flowDown`: the map that follows each orbit of the
  stabilized flow to the level `{f₀ + |z|² = 0}`.
* `SymplecticGeometry.LefschetzStabilization.legendrianLift`: the Legendrian lift
  `u ↦ (L u, √N e^{i (2πj/m - h u / N)})`.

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
* `SymplecticGeometry.LefschetzStabilization.isRegularValue_function_zero`: `0` is a regular
  value of `f₀ + |z|²` whenever the critical points of `f₀` lie in `{f₀ < 0}`.
* `SymplecticGeometry.LefschetzStabilization.exists_nonpos_function_flow_eq_zero`,
  `SymplecticGeometry.LefschetzStabilization.mapsTo_flowDown` and
  `SymplecticGeometry.LefschetzStabilization.flowDown_eq_self`: each backward orbit from
  `{f₀ + |z|² ≥ 0}` reaches the zero level, `flowDown` maps `{f₀ + |z|² ≥ 0}` into it and is the
  identity on it.
* `SymplecticGeometry.LefschetzStabilization.contMDiffOn_flowDown`: `flowDown` is smooth on
  `{f₀ + |z|² > 0}`.
* `SymplecticGeometry.LefschetzStabilization.mpullback_flowDown_apply` and
  `SymplecticGeometry.LefschetzStabilization.interior_apply_mfderiv_flowDown_comp_eq_zero`:
  `flowDown` pulls the Liouville form back to `e^τ` times itself, so it keeps maps isotropic
  for the Liouville form.
* `SymplecticGeometry.LefschetzStabilization.isSmoothEmbedding_legendrianLift`: the lift of a
  smooth embedding is a smooth embedding.
* `SymplecticGeometry.LefschetzStabilization.mpullback_interior_legendrianLift`: for `N > 0`,
  the Liouville form `ι_{(X₀, z/2)} (ω₀ ⊕ 2 dx ∧ dy)` pulls back to zero along the lift.
* `SymplecticGeometry.LefschetzStabilization.function_legendrianLift_pos`: `f₀ + |z|²` is
  positive on the lift once `f₀ ∘ L + N > 0`.
* `SymplecticGeometry.LefschetzStabilization.exists_disjoint_range_legendrianLift`: at large
  levels the lifts of different indices have disjoint ranges.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §6 (the stabilization `W₀ × ℂ`, its sublevel and the Legendrian
  lifts of the vanishing cycles).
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
@[simp]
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
  rw [stdPlaneForm_apply, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- **The Liouville form on a circle.** Along the circle `circleMap 0 √N : t ↦ √N e^{it}` of
radius `√N`, for `N ≥ 0`, the Liouville form `ι_{z/2} (2 dx ∧ dy)` of the plane takes the value
`N` on the velocity of the circle: it pulls back to `N dt`. -/
theorem stdPlaneForm_circle {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    stdPlaneForm ((2⁻¹ : ℝ) • circleMap 0 √N t) (deriv (circleMap 0 √N) t) = N := by
  rw [deriv_circleMap, stdPlaneForm_smul_mul_I, norm_circleMap_zero,
    abs_of_nonneg (Real.sqrt_nonneg N), Real.sq_sqrt hN]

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
  hf₀.comp_fst_add_comp_snd_chartedSpaceProd isMorse_norm_sq

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
/-- The critical points of `f₀ + |z|²` are the points `(p, 0)` with `p` a critical point of
`f₀`. -/
theorem criticalPoints_function {f₀ : M₀ → ℝ} (hf₀ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₀) :
    criticalPoints 𝓘(ℝ, E × ℂ) (function f₀) = criticalPoints 𝓘(ℝ, E) f₀ ×ˢ {0} := by
  rw [function, criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd hf₀
    ((contDiff_norm_sq ℝ (n := ∞)).contMDiff.mdifferentiable (by simp))]
  rw [criticalPoints_norm_sq]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
/-- If every critical point of `f₀` lies in `{f₀ < 0}`, so does every critical point of
`f₀ + |z|²`. -/
theorem function_lt_zero_of_mem_criticalPoints {f₀ : M₀ → ℝ}
    (hf₀ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₀)
    (hneg : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < 0) {p : M₀ × ℂ}
    (hp : p ∈ criticalPoints 𝓘(ℝ, E × ℂ) (function f₀)) : function f₀ p < 0 := by
  rw [criticalPoints_function hf₀] at hp
  obtain ⟨hp, hp0⟩ := hp
  rw [mem_singleton_iff] at hp0
  rw [function_apply, hp0, norm_zero, zero_pow two_ne_zero, add_zero]
  exact hneg _ hp

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
/-- If every critical point of `f₀` lies in `{f₀ < 0}`, then `0` is a regular value of
`f₀ + |z|²`. -/
theorem isRegularValue_function_zero {f₀ : M₀ → ℝ} (hf₀ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₀)
    (hneg : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < 0) :
    IsRegularValue 𝓘(ℝ, E × ℂ) 𝓘(ℝ) (function f₀) 0 := by
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨p, hp, h⟩
  exact (function_lt_zero_of_mem_criticalPoints hf₀ hneg hp).ne h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] in
/-- If every critical point of `f₀` lies in `{f₀ < 0}`, then `f₀ + |z|²` has no critical point
in the band `{0 ≤ f₀ + |z|² < c}`. -/
theorem criticalPoints_function_inter_preimage_Ico_eq_empty {f₀ : M₀ → ℝ}
    (hf₀ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₀)
    (hneg : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < 0) (c : ℝ) :
    criticalPoints 𝓘(ℝ, E × ℂ) (function f₀) ∩ function f₀ ⁻¹' Ico 0 c = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hp ↦
    (function_lt_zero_of_mem_criticalPoints hf₀ hneg hp.1).not_ge hp.2.1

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
  hW.prod isWeinsteinStructure_stdPlane isMorse_norm_sq

/-! ### The backward flow to the zero level -/

namespace LefschetzStabilization

variable [T2Space M₀] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀} {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M₀ → ℝ}

/-- The map that follows the orbit of each point of `M₀ × ℂ` under the flow `φ` of the stabilized
field `(X₀, z / 2)` to the level `{f₀ + |z|² = 0}`: `p ↦ φ_{τ p} p`, for `τ p` the crossing time
`Flow.levelCrossingTime φ (f₀ + |z|²) 0 p`. When the critical points of `f₀` lie in `{f₀ < 0}`,
it maps `{f₀ + |z|² ≥ 0}` into that level
(`SymplecticGeometry.LefschetzStabilization.mapsTo_flowDown`), is the identity on the level, and
is smooth on `{f₀ + |z|² > 0}` (`SymplecticGeometry.LefschetzStabilization.contMDiffOn_flowDown`).
-/
noncomputable def flowDown (hW : IsWeinsteinStructure ω₀ X₀ f₀) (p : M₀ × ℂ) : M₀ × ℂ :=
  hW.lefschetzStabilization.flow
    (Flow.levelCrossingTime hW.lefschetzStabilization.flow (function f₀) 0 p) p

/-- `flowDown hW p` is the point of the orbit of `p` at the time the orbit crosses the level
`{f₀ + |z|² = 0}`. -/
theorem flowDown_def (hW : IsWeinsteinStructure ω₀ X₀ f₀) (p : M₀ × ℂ) :
    flowDown hW p = hW.lefschetzStabilization.flow
      (Flow.levelCrossingTime hW.lefschetzStabilization.flow (function f₀) 0 p) p :=
  (rfl)

variable (hW : IsWeinsteinStructure ω₀ X₀ f₀)
  (hneg : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < 0)
include hneg

/-- **Backward orbits reach the zero level.** If the critical points of `f₀` lie in
`{f₀ < 0}`, the orbit under the stabilized flow of every point `p` with `f₀ + |z|² ≥ 0` at `p`
meets the level `{f₀ + |z|² = 0}` at some time `t ≤ 0`. -/
theorem exists_nonpos_function_flow_eq_zero {p : M₀ × ℂ} (hp : 0 ≤ function f₀ p) :
    ∃ t ≤ 0, function f₀ (hW.lefschetzStabilization.flow t p) = 0 :=
  hW.lefschetzStabilization.exists_nonpos_flow_apply_eq
    (criticalPoints_function_inter_preimage_Ico_eq_empty
      (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp)) hneg _)
    ⟨hp, lt_add_one _⟩

/-- **`flowDown` lands in the zero level.** If the critical points of `f₀` lie in `{f₀ < 0}`,
then `f₀ + |z|²` vanishes at `flowDown hW p` for every `p` with `f₀ + |z|² ≥ 0` at `p`. -/
theorem function_flowDown {p : M₀ × ℂ} (hp : 0 ≤ function f₀ p) :
    function f₀ (flowDown hW p) = 0 :=
  hW.lefschetzStabilization.mapsTo_flow_levelCrossingTime
    (criticalPoints_function_inter_preimage_Ico_eq_empty
      (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp)) hneg _)
    ⟨hp, lt_add_one (function f₀ p)⟩

/-- If the critical points of `f₀` lie in `{f₀ < 0}`, `flowDown` maps `{f₀ + |z|² ≥ 0}` into the
level `{f₀ + |z|² = 0}`. -/
theorem mapsTo_flowDown :
    MapsTo (flowDown hW) {p | 0 ≤ function f₀ p} {p | function f₀ p = 0} :=
  fun _ hp ↦ function_flowDown hW hneg hp

/-- If the critical points of `f₀` lie in `{f₀ < 0}`, `flowDown` is the identity on the level
`{f₀ + |z|² = 0}`. -/
theorem flowDown_eq_self {p : M₀ × ℂ} (hp : function f₀ p = 0) : flowDown hW p = p := by
  have h0 : (0 : ℝ) = Flow.levelCrossingTime hW.lefschetzStabilization.flow (function f₀) 0 p :=
    (hW.lefschetzStabilization.eq_levelCrossingTime_iff
      (criticalPoints_function_inter_preimage_Ico_eq_empty
        (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp)) hneg 1)
      ⟨hp.ge, hp ▸ zero_lt_one⟩).2 (by rwa [Flow.map_zero_apply])
  rw [flowDown_def, ← h0, Flow.map_zero_apply]

/-- If the critical points of `f₀` lie in `{f₀ < 0}`, `flowDown` is smooth at every point `p`
with `f₀ + |z|² ≥ 0` at `p`. -/
theorem contMDiffAt_flowDown {p : M₀ × ℂ} (hp : 0 ≤ function f₀ p) :
    ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (⊤ : ℕ∞) (flowDown hW) p := by
  have hWs := hW.lefschetzStabilization
  have hreg := isRegularValue_function_zero
    (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp)) hneg
  obtain ⟨t, -, ht⟩ := exists_nonpos_function_flow_eq_zero hW hneg hp
  exact (hWs.contMDiffOn_flow_levelCrossingTime_of_isRegularValue hreg).contMDiffAt
    ((hWs.isOpen_setOfPred_exists_flow_apply_eq_of_isRegularValue hreg).mem_nhds ⟨t, ht⟩)

/-- **`flowDown` is smooth.** If the critical points of `f₀` lie in `{f₀ < 0}`, `flowDown` is
smooth on `{f₀ + |z|² > 0}`. -/
theorem contMDiffOn_flowDown :
    ContMDiffOn 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (⊤ : ℕ∞) (flowDown hW) {p | 0 < function f₀ p} :=
  fun _ hp ↦ (contMDiffAt_flowDown hW hneg (le_of_lt hp)).contMDiffWithinAt

/-- **`flowDown` scales the Liouville form.** If the critical points of `f₀` lie in
`{f₀ < 0}` and `f₀ + |z|² ≥ 0` at `p`, then `flowDown` pulls the Liouville form
`λ = ι_{(X₀, z/2)} (ω₀ ⊕ 2 dx ∧ dy)` back to `e^{τ p} λ_p` at `p`, for `τ p` the time at which
the orbit of `p` crosses the level `{f₀ + |z|² = 0}`. -/
theorem mpullback_flowDown_apply {p : M₀ × ℂ} (hp : 0 ≤ function f₀ p) :
    mpullback 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (flowDown hW) (RoughForm.interior (field X₀) (form ω₀).val)
      p =
      Real.exp (Flow.levelCrossingTime hW.lefschetzStabilization.flow (function f₀) 0 p) •
        RoughForm.interior (field X₀) (form ω₀).val p := by
  have hWs := hW.lefschetzStabilization
  have hreg := isRegularValue_function_zero
    (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp)) hneg
  obtain ⟨t, -, ht⟩ := exists_nonpos_function_flow_eq_zero hW hneg hp
  have hτ := ((hWs.contMDiffOn_levelCrossingTime_of_isRegularValue hreg).contMDiffAt
    ((hWs.isOpen_setOfPred_exists_flow_apply_eq_of_isRegularValue hreg).mem_nhds
      ⟨t, ht⟩)).mdifferentiableAt (by simp)
  exact hWs.mpullback_flow_timeChange_apply hτ

/-- **`flowDown` keeps maps isotropic for the Liouville form.** Let the critical points of `f₀`
lie in `{f₀ < 0}`, and let `g : N → M₀ × ℂ` be differentiable at `y`, with `f₀ + |z|² ≥ 0` at
`g y`, such that the Liouville form `λ = ι_{(X₀, z/2)} (ω₀ ⊕ 2 dx ∧ dy)` vanishes at `g y` on the
image of the differential of `g` at `y`. Then `λ` vanishes at `flowDown hW (g y)` on the image of
the differential of `flowDown hW ∘ g` at `y`. -/
theorem interior_apply_mfderiv_flowDown_comp_eq_zero {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : N → M₀ × ℂ} {y : N} (hg : MDifferentiableAt IN 𝓘(ℝ, E × ℂ) g y)
    (hgy : 0 ≤ function f₀ (g y))
    (h0 : ∀ v : TangentSpace IN y,
      RoughForm.interior (field X₀) (form ω₀).val (g y) ![mfderiv IN 𝓘(ℝ, E × ℂ) g y v] = 0)
    (v : TangentSpace IN y) :
    RoughForm.interior (field X₀) (form ω₀).val (flowDown hW (g y))
      ![mfderiv IN 𝓘(ℝ, E × ℂ) (flowDown hW ∘ g) y v] = 0 := by
  rw [mfderiv_comp y ((contMDiffAt_flowDown hW hneg hgy).mdifferentiableAt (by simp)) hg,
    ContinuousLinearMap.comp_apply, ← mpullback_apply_one, mpullback_flowDown_apply hW hneg hgy,
    smul_apply, h0, smul_zero]

end LefschetzStabilization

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
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k)) × ℂ) 𝓘(ℝ) (function f₀) 0 :=
  isRegularValue_function_zero
    (hF.isWeinsteinStructure.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))
    hF.lt_zero_of_mem_criticalPoints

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

/-! ### The Legendrian lifts of the vanishing cycles -/

namespace LefschetzStabilization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Type*} [TopologicalSpace S]
  [ChartedSpace F S] {m : ℕ}

/-- The **Legendrian lift** of a map `L : S → M₀` with a function `h : S → ℝ`, at the level `N`
and the index `j : Fin m`: the map `u ↦ (L u, √N e^{i (2πj/m - h u / N)})` into `M₀ × ℂ`. When
`L` is a vanishing cycle with `L^*λ₀ = dh` and `N > 0`, the Liouville form of the stabilization
pulls back to zero along it (`mpullback_interior_legendrianLift`): the angle `-h/N` on the
circle of radius `√N` cancels the Liouville form of the fibre. The index `j` places the lifts of
different cycles near different angles `2πj/m`. -/
noncomputable def legendrianLift (L : S → M₀) (h : S → ℝ) (N : ℝ) (j : Fin m) : S → M₀ × ℂ :=
  fun u ↦ (L u, circleMap 0 √N (2 * Real.pi * j / m - h u / N))

omit [TopologicalSpace M₀] [TopologicalSpace S] in
@[simp]
theorem legendrianLift_apply (L : S → M₀) (h : S → ℝ) (N : ℝ) (j : Fin m) (u : S) :
    legendrianLift L h N j u = (L u, circleMap 0 √N (2 * Real.pi * j / m - h u / N)) :=
  (rfl)

omit [TopologicalSpace M₀] [TopologicalSpace S] in
/-- For `N ≥ 0`, the stabilized function `f₀ + |z|²` takes the value `f₀ (L u) + N` at the
Legendrian lift of `u`. -/
theorem function_legendrianLift {L : S → M₀} (h : S → ℝ) (f₀ : M₀ → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (j : Fin m) (u : S) : function f₀ (legendrianLift L h N j u) = f₀ (L u) + N := by
  rw [function_apply, legendrianLift_apply, norm_circleMap_zero, sq_abs, Real.sq_sqrt hN]

omit [TopologicalSpace M₀] [TopologicalSpace S] in
/-- The stabilized function `f₀ + |z|²` is positive on a Legendrian lift at a level `N` with
`f₀ ∘ L + N > 0`, such as any `N > -min f₀`. -/
theorem function_legendrianLift_pos {L : S → M₀} (h : S → ℝ) {f₀ : M₀ → ℝ} {N : ℝ}
    (hN : ∀ u, -f₀ (L u) < N) (j : Fin m) (u : S) :
    0 < function f₀ (legendrianLift L h N j u) := by
  rw [function_apply, legendrianLift_apply, norm_circleMap_zero, sq_abs]
  have hN' : N ≤ √N ^ 2 := by
    rcases le_total 0 N with h0 | h0
    · rw [Real.sq_sqrt h0]
    · exact h0.trans (sq_nonneg _)
  linarith [hN u]

omit [TopologicalSpace M₀] in
/-- **The Legendrian lifts are disjoint at large levels.** For continuous functions `h j` on a
compact space `S`, there is a level `N₀` such that for every `N ≥ N₀` the Legendrian lifts of
different indices `i ≠ j` have disjoint ranges: their angles stay within `max |h| / N` of
`2πi/m` and `2πj/m`. -/
theorem exists_disjoint_range_legendrianLift [CompactSpace S] (L : Fin m → S → M₀)
    {h : Fin m → S → ℝ} (hh : ∀ j, Continuous (h j)) :
    ∃ N₀, ∀ N, N₀ ≤ N → Pairwise fun i j ↦
      Disjoint (range (legendrianLift (L i) (h i) N i))
        (range (legendrianLift (L j) (h j) N j)) := by
  obtain ⟨B, hB⟩ := (isCompact_univ (X := Fin m × S)).exists_bound_of_continuousOn
    (f := fun p ↦ h p.1 p.2) (continuous_prod_of_discrete_left.2 hh).continuousOn
  refine ⟨|B| * m / Real.pi + 1, fun N hN i j hij ↦ Set.disjoint_left.2 ?_⟩
  have hpi := Real.pi_pos
  have hBm : 0 ≤ |B| * m / Real.pi := by positivity
  have hN0 : 0 < N := by linarith
  have hBN : |B| * m < Real.pi * N := by
    rw [div_add_one hpi.ne', div_le_iff₀ hpi] at hN
    nlinarith
  have hb (k : Fin m) (u : S) : |h k u| ≤ |B| := (hB (k, u) (mem_univ _)).trans (le_abs_self B)
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  rw [legendrianLift_apply, legendrianLift_apply, Prod.mk.injEq] at hv
  -- Equal points of the circle have angles that differ by `2πn`.
  have hv2 := hv.2
  rw [circleMap_eq_circleMap_iff 0 (Real.sqrt_pos.2 hN0).ne'] at hv2
  obtain ⟨n, hn⟩ := hv2
  have hn' : 2 * Real.pi * j / m - h j v / N =
      2 * Real.pi * i / m - h i u / N + n * (2 * Real.pi) := by
    simpa using congrArg Complex.im hn
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  have hz : (((j : ℤ) - i - n * m : ℤ) : ℝ) * (2 * Real.pi * N) = m * (h j v - h i u) := by
    field_simp at hn'
    push_cast
    linear_combination hn'
  -- So the integer `j - i - n m` has absolute value less than `1`.
  have hlt : |(((j : ℤ) - i - n * m : ℤ) : ℝ)| < 1 := by
    have h2 : |h j v - h i u| ≤ 2 * |B| := (abs_sub _ _).trans (by linarith [hb j v, hb i u])
    have h3 : |(((j : ℤ) - i - n * m : ℤ) : ℝ)| * (2 * Real.pi * N) ≤ m * (2 * |B|) := by
      rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi * N), ← abs_mul, hz, abs_mul,
        abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left h2 hm.le
    by_contra! h4
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * N)]
  have hz0 : (j : ℤ) - i - n * m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  have hji : (j : ℤ) - i = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := m) ⟨n, by linarith⟩
      (by have := i.isLt; have := j.isLt; rw [abs_lt]; omega)
  exact hij (Fin.ext (by omega))

variable [IsManifold 𝓘(ℝ, F) ∞ S] {L : S → M₀} {h : S → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] [IsManifold 𝓘(ℝ, F) ∞ S] in
/-- The Legendrian lift of smooth maps `L` and `h` is smooth. -/
theorem contMDiff_legendrianLift (hL : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ L)
    (hh : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ h) (N : ℝ) (j : Fin m) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E × ℂ) ∞ (legendrianLift L h N j) := by
  rw [modelWithCornersSelf_prod]
  exact hL.prodMk ((contDiff_circleMap 0 √N).contMDiff.comp
    (contMDiff_const.sub (hh.div_const N)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀] [IsManifold 𝓘(ℝ, F) ∞ S] in
/-- The derivative of the Legendrian lift: `v ↦ (dL v, -(dh v / N) · ∂_θ(√N e^{iθ}))`. -/
theorem hasMFDerivAt_legendrianLift {u : S} (hL : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) L u)
    (hh : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) h u) (N : ℝ) (j : Fin m) :
    HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E × ℂ) (legendrianLift L h N j) u
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) L u).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ
          ((-N⁻¹) • deriv (circleMap 0 √N) (2 * Real.pi * j / m - h u / N))).comp
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ) h u))) := by
  have hψ : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * j / m - t / N) (-N⁻¹) (h u) := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id (h u)).div_const N).const_sub (2 * Real.pi * j / m)
  have hg := (((hasDerivAt_circleMap 0 √N _).scomp (h u) hψ).hasFDerivAt.hasMFDerivAt).comp u
    hh.hasMFDerivAt
  rw [deriv_circleMap, modelWithCornersSelf_prod]
  exact hL.hasMFDerivAt.prodMk hg

/-- **The Legendrian lift is a smooth embedding.** If `L` is a smooth embedding of a
boundaryless manifold `S` and `h` is smooth, then the Legendrian
lift `u ↦ (L u, √N e^{i (2πj/m - h u / N)})` is a smooth embedding into `M₀ × ℂ`, for every level
`N`. -/
theorem isSmoothEmbedding_legendrianLift
    (hL : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ L) (hh : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ h) (N : ℝ)
    (j : Fin m) : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E × ℂ) ∞ (legendrianLift L h N j) := by
  have hc := contMDiff_legendrianLift hL.contMDiff hh N j
  rw [modelWithCornersSelf_prod] at hc ⊢
  exact ⟨hL.isImmersion.prodMk (contMDiff_snd.comp hc) (by simp),
    Topology.IsEmbedding.of_comp hc.continuous continuous_fst hL.isEmbedding⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ S] in
/-- **The Legendrian lift is isotropic for the Liouville form.** If `L` pulls the Liouville form
`λ₀ = ι_{X₀} ω₀` of the fibre back to `dh`, then for `N > 0` the Legendrian lift pulls the
Liouville form `ι_{(X₀, z/2)} (ω₀ ⊕ 2 dx ∧ dy)` of the stabilization back to zero: on the circle
of radius `√N` the plane's Liouville form is `N dθ` (`SymplecticGeometry.stdPlaneForm_circle`),
and the angle `-h/N` turns it into `-dh`. -/
theorem mpullback_interior_legendrianLift {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀}
    {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x} (hL : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) L)
    (hh : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ) h)
    (hLh : mpullback 𝓘(ℝ, F) 𝓘(ℝ, E) L (RoughForm.interior X₀ ω₀.val) =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, F) h)) {N : ℝ} (hN : 0 < N) (j : Fin m) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, E × ℂ) (legendrianLift L h N j)
      (RoughForm.interior (field X₀) (form ω₀).val) = 0 := by
  funext u
  ext w
  obtain ⟨v, rfl⟩ : ∃ v, w = ![v] := ⟨w 0, by ext i; fin_cases i; rfl⟩
  have h1 := congr($hLh u ![v])
  rw [mpullback_apply_one, RoughForm.interior_apply, mextDeriv_ofFunction_apply,
    ← SmoothBundleForm.eval₂_apply] at h1
  rw [mpullback_apply_one, RoughForm.interior_apply, ← SmoothBundleForm.eval₂_apply,
    (hasMFDerivAt_legendrianLift (hL u) (hh u) N j).mfderiv, field_apply]
  set x : ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ) h u v
  -- The plane's term is `x · (-1/N) · N = -x`, and the fibre's term is `x` by `hLh`.
  have hB : stdPlaneForm ((2⁻¹ : ℝ) • circleMap 0 √N (2 * Real.pi * j / m - h u / N))
      (x • ((-N⁻¹) • deriv (circleMap 0 √N) (2 * Real.pi * j / m - h u / N))) = -x := by
    have hc := stdPlaneForm_circle hN.le (2 * Real.pi * j / m - h u / N)
    beta_reduce at hc ⊢
    rw [map_smul, map_smul, hc, smul_eq_mul, smul_eq_mul]
    field_simp
  refine (eval₂_form_mk ω₀ (legendrianLift L h N j u) (X₀ (L u))
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) L u v) _
    (x • ((-N⁻¹) • deriv (circleMap 0 √N) (2 * Real.pi * j / m - h u / N)))).trans ?_
  -- The base point of the fibre's term is `L u` only up to unfolding `legendrianLift`.
  erw [hB, h1]
  simp

end LefschetzStabilization

end SymplecticGeometry

end
