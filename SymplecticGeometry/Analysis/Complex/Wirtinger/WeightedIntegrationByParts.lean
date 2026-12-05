/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import SymplecticGeometry.Algebra.BigOperators.Pairs
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted integration by parts for `(0,1)`-forms

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let
`φ : V → ℝ` be a weight. Against the measure `e^{-φ} μ`, the formal adjoint of `∂̄ₑ` is `-δₑ`,
where `δₑ u = ∂ₑ u - (∂ₑ φ) u = e^{φ} ∂ₑ (e^{-φ} u)` is the Wirtinger derivative twisted by the
weight. This file proves that fact, also along a vector field, computes the commutator of `δᵥ`
with `∂̄ₑ`, and combines the two into Hörmander's identity for compactly supported `(0,1)`-forms
with one weight, the flat computation behind the basic `L²` estimate for `∂̄`.

## Main results

* `SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg`:
  weighted integration by parts, `∫ δₑu * conj w * e^{-φ} = -∫ u * conj (∂̄ₑw) * e^{-φ}`.
  It applies `TauCeti.integral_wirtingerDeriv_apply_mul_conj_eq_neg` to `e^{-φ} u`,
  with the chain rule `TauCeti.wirtingerDeriv_cexp_apply`.
* `SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul`:
  the same along a `C¹` vector field `X`,
  `∫ δ_X u * conj w * e^{-φ} = -∫ u * (conj (∂̄_X w) + div X * conj w) * e^{-φ}`,
  where `div X` is the complex trace of `∂X`. In a basis `b`, `X = ∑ₖ Xₖ • b k`; the previous
  result in the direction `b k`, applied to `u` and `conj Xₖ * w`, gives the `k`-th term, and
  `TauCeti.trace_wirtingerDeriv_eq_sum` sums the terms `∂_{b k} Xₖ` to `div X`.
* `SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn`:
  the same identity when `φ`, `X`, `u`, `w` are only `C¹` on an open set `D` containing the
  compact support of `u`. A smooth cutoff `χ` (Tau Ceti's `IsCompact.exists_contDiff_cutoff`),
  equal to `1` near `tsupport u` and supported in `D`, turns `φ`, `X`, `w` into `C¹` data on `V`
  (`ContDiffOn.contDiff_smul_of_tsupport_subset`) whose integrands agree with the old ones.
  `SymplecticGeometry.integrable_wirtingerDeriv_sub_mul_conj_mul_exp_of_contDiffOn` and
  `SymplecticGeometry.integrable_mul_conj_conjWirtingerDeriv_add_trace_mul_exp_of_contDiffOn`
  say that its two integrands are integrable, for a measure finite on compact sets.
* `wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul_sub_add`:
  the commutator of `δ` and `∂̄` along two vector fields `X`, `Y` differentiable at `z`,
  `δ_Y (∂̄_X w) - ∂̄_X (δ_Y w) = L(X, Y) w - δ_{V₁} w + ∂̄_{V₂} w` with `L = TauCeti.leviForm φ z`,
  `V₁ = ∂̄Y(z) (X z)` and `V₂ = ∂̄X(z) (Y z)`; the two extra terms come from differentiating the
  fields (`TauCeti.wirtingerDeriv_clmₛₗ_apply_apply`, `TauCeti.conjWirtingerDeriv_clm_apply_apply`),
  and the derivatives of `φ` enter them only through `δ`. The rest is the identity
  `L(e, v) = ∂ᵥ ∂̄ₑ φ` (Tau Ceti's `TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm`) and
  `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`.
* `SymplecticGeometry.wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul`:
  its case of constant fields, `δᵥ (∂̄ₑ w) - ∂̄ₑ (δᵥ w) = L(e, v) w`.
* `SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq_add`:
  for a `C¹` field `X`, a `C²` field `Y` and functions `u`, `w`, the first compactly supported,
  `∫ δ_X u * conj (δ_Y w) * e^{-φ}` equals
  `∫ (conj L(X, Y) * u * conj w + ∂̄_Y u * conj (∂̄_X w)) * e^{-φ}` plus the integral against
  `e^{-φ}` of `SymplecticGeometry.weightedPairingRemainder`, lower-order terms whose
  coefficients are holomorphic divergences of `X`, `Y` and `V₁ = ∂̄_X Y`. Integrate by parts
  along `X`, apply the commutator along vector fields, then integrate by parts along `Y` to move
  `δ_Y` off `∂̄_X w` and along `V₁` to move `δ_{V₁}` off `w`.
* `SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq`:
  its case of constant fields `e`, `v`, where the lower-order terms vanish,
  `∫ δₑu * conj (δᵥw) * e^{-φ} = ∫ (conj L(e, v) * u * conj w + ∂̄ᵥu * conj (∂̄ₑw)) * e^{-φ}`.
* `SymplecticGeometry.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add`:
  for a family `X = (X j)` of `C²` vector fields indexed by a finite linear order and `C²`
  compactly supported functions `fⱼ`, with `δⱼ`, `∂̄ⱼ` taken along `X j`,
  `∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}` equals
  `∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} + Re ∑ⱼₖ Rⱼₖ`, with `ξ = ∑ⱼ fⱼ • X j` and `Rⱼₖ` the
  lower-order integral of the pairing identity for `fⱼ`, `fₖ` along `X j`, `X k`, the
  integral against `e^{-φ}` of
  `rⱼₖ = SymplecticGeometry.weightedPairingRemainder φ (X j) (X k) (f j) (f k)`. Apply the
  pairing identity to each pair `(j, k)` and sum; the sum over the pairs `j < k` comes from
  `Finset.sum_sum_lt_sub_swap_mul_star_sub_swap`, and the Levi term from
  `TauCeti.ofReal_re_leviForm_sum_smul_sum_smul`.
* `SymplecticGeometry.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq`:
  its case of constant fields, given by a family of vectors `b`, such as a basis,
  where every `Rⱼₖ` vanishes,
  `∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ} = ∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ}`,
  with `ξ = ∑ⱼ fⱼ • b j`.
* `SymplecticGeometry.exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent`: for
  `C²` fields `X j`, as many as `finrank ℂ V`, that form a basis at each point of a compact set
  `K`, one constant `C`, chosen before the weight and the functions, bounds `∑ⱼₖ rⱼₖ` at
  each `z ∈ K` by
  `C (∑ⱼ |fⱼ|) (∑ⱼ |fⱼ| + |∑ⱼ δⱼ fⱼ| + ∑ⱼₖ |∂̄ₖ fⱼ|)`. The coefficients `div X k`, `div V₁` and
  the directions `V₁`, `V₂` are continuous, so bounded on `K`; the derivatives along `V₁`, `V₂`
  are bounded through the frame by
  `IsCompact.exists_norm_apply_le_mul_sum_norm_apply_of_linearIndependent`; and the terms with
  `δₖ fₖ` sum to `(∑ⱼ div X j fⱼ) conj (∑ₖ δₖ fₖ)`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.2, (4.2.8) and (4.2.9), and §5.2 for vector fields.
-/

public section

open Complex ComplexConjugate MeasureTheory

namespace SymplecticGeometry

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

section Commutator

/-- **The commutator of `∂̄` with the weighted derivative along vector fields.** Let `φ` be a
real weight and `w` a function, both of class `C²` at `z`, and let `X`, `Y` be vector fields real
differentiable at `z`. Write `δ_Y u = ∂_Y u - (∂_Y φ) u` and `∂̄_X u = ∂̄u(·) (X ·)`. Then
`δ_Y (∂̄_X w) - ∂̄_X (δ_Y w) = L(X, Y) w - δ_{V₁} w + ∂̄_{V₂} w` at `z`, where
`L = leviForm φ z`, the directions `V₁ = ∂̄Y(z) (X z)` and `V₂ = ∂̄X(z) (Y z)` are fixed, and
`L(X, Y)` is evaluated at `X z`, `Y z`. For constant fields the last two terms vanish: this is
`wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul_sub_add
    {w : V → ℂ} {φ : V → ℝ} {X Y : V → V} {z : V} (hw : ContDiffAt ℝ 2 w z)
    (hφ : ContDiffAt ℝ 2 φ z) (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
    (wirtingerDeriv (fun y ↦ conjWirtingerDeriv w y (X y)) z (Y z) -
        wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Y z) * conjWirtingerDeriv w z (X z)) -
      conjWirtingerDeriv
        (fun y ↦ wirtingerDeriv w y (Y y) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) y (Y y) * w y) z
        (X z) =
      leviForm φ z (X z) (Y z) * w z -
        (wirtingerDeriv w z (conjWirtingerDeriv Y z (X z)) -
          wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (conjWirtingerDeriv Y z (X z)) * w z) +
        conjWirtingerDeriv w z (conjWirtingerDeriv X z (Y z)) := by
  have hφc : ContDiffAt ℝ 2 (fun y ↦ (φ y : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hφ
  have hT {g : V → ℂ} (hg : ContDiffAt ℝ 2 g z) : DifferentiableAt ℝ (wirtingerDeriv g) z :=
    (hg.wirtingerDeriv (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd {g : V → ℂ} (hg : ContDiffAt ℝ 2 g z) :
      DifferentiableAt ℝ (fun y ↦ wirtingerDeriv g y (Y y)) z := by
    have h := ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).differentiableAt.comp z
      (hT hg)).clm_apply hY
    simpa using h
  have hw1 : DifferentiableAt ℝ w z := hw.differentiableAt (by norm_num)
  have hm := conjWirtingerDeriv_smul_apply (hd hφc) hw1 (X z)
  simp only [smul_eq_mul] at hm
  -- the Leibniz rule with the constant field `X z`, which takes `∂` inside the evaluation
  have hc := wirtingerDeriv_clmₛₗ_apply_apply hw.differentiableAt_conjWirtingerDeriv
    (differentiableAt_const (X z)) (Y z)
  rw [(differentiableAt_const (X z)).conjWirtingerDeriv_eq_zero, zero_apply, map_zero,
    zero_add] at hc
  -- Differentiating the fields gives the two first-order terms; the rest is the commutator in
  -- the fixed directions `X z` and `Y z`.
  rw [conjWirtingerDeriv_fun_sub (g₂ := fun y ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) y (Y y) * w y)
    (hd hw) ((hd hφc).mul hw1), sub_apply, hm,
    wirtingerDeriv_clmₛₗ_apply_apply hw.differentiableAt_conjWirtingerDeriv hX, ← hc,
    conjWirtingerDeriv_clm_apply_apply (hT hw) hY, conjWirtingerDeriv_clm_apply_apply (hT hφc) hY,
    ← conjWirtingerDeriv_clm_apply_const_apply (hT hw),
    ← conjWirtingerDeriv_clm_apply_const_apply (hT hφc),
    conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hφ, wirtingerDeriv_conjWirtingerDeriv_comm hw]
  ring

/-- **The commutator of `∂̄` with the weighted derivative.** Write
`δᵥ w = ∂ᵥ w - (∂ᵥ φ) w` for the derivative along `v` twisted by a real weight `φ`, so that
`δᵥ w = e^{φ} ∂ᵥ (e^{-φ} w)`. For `w` and `φ` of class `C²` at `z`,
`δᵥ (∂̄ₑ w) - ∂̄ₑ (δᵥ w) = (∂ᵥ ∂̄ₑ φ) w`, and the mixed second derivative `∂ᵥ ∂̄ₑ φ` is the Levi
form `leviForm φ z e v`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul {w : V → ℂ}
    {φ : V → ℝ} {z : V} (hw : ContDiffAt ℝ 2 w z) (hφ : ContDiffAt ℝ 2 φ z) (e v : V) :
    (wirtingerDeriv (fun y ↦ conjWirtingerDeriv w y e) z v -
        wirtingerDeriv (fun y ↦ (φ y : ℂ)) z v * conjWirtingerDeriv w z e) -
      conjWirtingerDeriv
        (fun y ↦ wirtingerDeriv w y v - wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v * w y) z e =
      leviForm φ z e v * w z := by
  simpa using wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul_sub_add
    (X := fun _ ↦ e) (Y := fun _ ↦ v) hw hφ (differentiableAt_const _) (differentiableAt_const _)

end Commutator

section Remainder

/-- **The lower-order integrand of the weighted pairing along vector fields.** For a real weight
`φ`, vector fields `X`, `Y` and functions `u`, `w` on `V`, write `div Z` for the complex trace of
`∂Z`, `∂̄_Z f (z) = ∂̄f(z) (Z z)`, `δ_Y w = ∂_Y w - (∂_Y φ) w`, `V₁ = ∂̄_X Y` and `V₂ = ∂̄_Y X`.
This is the function
`conj (div Y) u conj (∂̄_X w) + u conj (∂̄_{V₂} w) + ∂̄_{V₁} u conj w + conj (div V₁) u conj w
  - div X u conj (δ_Y w)`,
whose integral against `e^{-φ} μ` is the lower-order term of
`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq_add`. -/
noncomputable def weightedPairingRemainder (φ : V → ℝ) (X Y : V → V) (u w : V → ℂ) (z : V) :
    ℂ :=
  conj (LinearMap.trace ℂ V (wirtingerDeriv Y z)) * u z * conj (conjWirtingerDeriv w z (X z)) +
    u z * conj (conjWirtingerDeriv w z (conjWirtingerDeriv X z (Y z))) +
    conjWirtingerDeriv u z (conjWirtingerDeriv Y z (X z)) * conj (w z) +
    conj (LinearMap.trace ℂ V (wirtingerDeriv (fun y ↦ conjWirtingerDeriv Y y (X y)) z)) *
      u z * conj (w z) -
    LinearMap.trace ℂ V (wirtingerDeriv X z) * u z *
      conj (wirtingerDeriv w z (Y z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Y z) * w z)

theorem weightedPairingRemainder_def (φ : V → ℝ) (X Y : V → V) (u w : V → ℂ) (z : V) :
    weightedPairingRemainder φ X Y u w z =
      conj (LinearMap.trace ℂ V (wirtingerDeriv Y z)) * u z *
          conj (conjWirtingerDeriv w z (X z)) +
        u z * conj (conjWirtingerDeriv w z (conjWirtingerDeriv X z (Y z))) +
        conjWirtingerDeriv u z (conjWirtingerDeriv Y z (X z)) * conj (w z) +
        conj (LinearMap.trace ℂ V (wirtingerDeriv (fun y ↦ conjWirtingerDeriv Y y (X y)) z)) *
          u z * conj (w z) -
        LinearMap.trace ℂ V (wirtingerDeriv X z) * u z *
          conj (wirtingerDeriv w z (Y z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Y z) * w z) :=
  (rfl)

/-- For constant vector fields the lower-order integrand vanishes. -/
@[simp]
theorem weightedPairingRemainder_const (φ : V → ℝ) (e v : V) (u w : V → ℂ) (z : V) :
    weightedPairingRemainder φ (fun _ ↦ e) (fun _ ↦ v) u w z = 0 := by
  simp [weightedPairingRemainder_def]

/-- The lower-order integrand vanishes at a point where both functions vanish: each of its terms
has the factor `u z` or `conj (w z)`. -/
theorem weightedPairingRemainder_eq_zero {φ : V → ℝ} {X Y : V → V} {u w : V → ℂ} {z : V}
    (hu : u z = 0) (hw : w z = 0) : weightedPairingRemainder φ X Y u w z = 0 := by
  simp [weightedPairingRemainder_def, hu, hw]

/-- For a `C¹` weight `φ`, a `C¹` field `X`, a `C²` field `Y` and `C¹` functions `u`, `w`, the
lower-order integrand is continuous. -/
theorem continuous_weightedPairingRemainder {φ : V → ℝ} {X Y : V → V} {u w : V → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 2 Y)
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    Continuous (weightedPairingRemainder φ X Y u w) := by
  have hV₁ : ContDiff ℝ 1 fun y ↦ conjWirtingerDeriv Y y (X y) :=
    hY.conjWirtingerDeriv_apply_of_contDiff (by norm_num) hX
  have h₁ := hY.continuous_trace_wirtingerDeriv (by norm_num)
  have h₂ := hV₁.continuous_trace_wirtingerDeriv le_rfl
  have h₃ := hX.continuous_trace_wirtingerDeriv le_rfl
  have h₄ := hw.continuous_wirtingerDeriv_apply_of_continuous hY.continuous
  have h₅ := hw.continuous_conjWirtingerDeriv_apply_of_continuous
    (hX.continuous_conjWirtingerDeriv_apply_of_continuous hY.continuous)
  have h₆ := hu.continuous_conjWirtingerDeriv_apply_of_continuous hV₁.continuous
  have h₇ := hw.continuous_conjWirtingerDeriv_apply_of_continuous hX.continuous
  have h₈ := (ofRealCLM.contDiff.comp hφ).continuous_wirtingerDeriv_apply_of_continuous
    hY.continuous
  have hu' := hu.continuous
  have hw' := hw.continuous
  simp only [funext (weightedPairingRemainder_def φ X Y u w)]
  fun_prop

end Remainder

section IntegrationByParts

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

/-- **Weighted integration by parts.** For a real `C¹` weight `φ` and `C¹` functions `u`, `w`,
one of them compactly supported, the twisted derivative `δₑu = ∂ₑu - (∂ₑφ) u` is minus the
formal adjoint of `∂̄ₑ` in `L²(e^{-φ} μ)`:
`∫ δₑu * conj w * e^{-φ} = -∫ u * conj (∂̄ₑw) * e^{-φ}`. -/
theorem integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg {u w : V → ℂ} {φ : V → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (h : HasCompactSupport u ∨ HasCompactSupport w) (e : V) :
    ∫ z, (wirtingerDeriv u z e - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e * u z) * conj (w z) *
        (Real.exp (-φ z) : ℂ) ∂μ =
      -∫ z, u z * conj (conjWirtingerDeriv w z e) * (Real.exp (-φ z) : ℂ) ∂μ := by
  have hφc : ContDiff ℝ 1 (fun y ↦ -(φ y : ℂ)) := (ofRealCLM.contDiff.comp hφ).neg
  have hE : ContDiff ℝ 1 (fun y ↦ cexp (-(φ y : ℂ))) := hφc.cexp
  have hg : ContDiff ℝ 1 (fun y ↦ cexp (-(φ y : ℂ)) * u y) := hE.mul hu
  have h' : HasCompactSupport (fun y ↦ cexp (-(φ y : ℂ)) * u y) ∨ HasCompactSupport w :=
    h.imp_left fun hu ↦ hu.mul_left
  have hneg : ∀ z, wirtingerDeriv (fun y ↦ -(φ y : ℂ)) z e =
      -wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e := fun z ↦ by
    simp only [wirtingerDeriv_apply, fderiv_fun_neg, neg_apply]; ring
  have h₁ : (fun z ↦ (wirtingerDeriv u z e - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e * u z) *
      conj (w z) * (Real.exp (-φ z) : ℂ)) =
      fun z ↦ wirtingerDeriv (fun y ↦ cexp (-(φ y : ℂ)) * u y) z e * conj (w z) := by
    ext z
    have hd := wirtingerDeriv_smul_apply (V := V) (W := ℂ)
      (hE.differentiable one_ne_zero z) (hu.differentiable one_ne_zero z) e
    simp only [smul_eq_mul] at hd
    rw [hd, wirtingerDeriv_cexp_apply (hφc.differentiable one_ne_zero z), hneg, ofReal_exp,
      ofReal_neg]
    ring
  have h₂ : (fun z ↦ u z * conj (conjWirtingerDeriv w z e) * (Real.exp (-φ z) : ℂ)) =
      fun z ↦ cexp (-(φ z : ℂ)) * u z * conj (conjWirtingerDeriv w z e) := by
    ext z; rw [ofReal_exp, ofReal_neg]; ring
  rw [h₁, h₂]
  exact integral_wirtingerDeriv_apply_mul_conj_eq_neg hg hw h' e

/-- **Weighted integration by parts along a vector field.** Let `φ` be a real `C¹` weight, `X` a
`C¹` vector field on `V`, and `u`, `w` functions of class `C¹`, one of them compactly supported.
Write `δ_X u = ∂_{X} u - (∂_{X} φ) u` for the twisted derivative along `X`, with
`∂_{X} u (z) = ∂u(z) (X z)`. Then
`∫ δ_X u * conj w * e^{-φ} = -∫ u * (conj (∂̄_{X} w) + (div X) * conj w) * e^{-φ}`, where
`∂̄_{X} w (z) = ∂̄w(z) (X z)` and `div X (z)` is the complex trace of `∂X(z)`, the holomorphic
divergence of `X`. For constant `X` this is
`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg`. -/
theorem integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul {u w : V → ℂ}
    {φ : V → ℝ} {X : V → V} (hφ : ContDiff ℝ 1 φ) (hX : ContDiff ℝ 1 X) (hu : ContDiff ℝ 1 u)
    (hw : ContDiff ℝ 1 w) (h : HasCompactSupport u ∨ HasCompactSupport w) :
    ∫ z, (wirtingerDeriv u z (X z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X z) * u z) *
        conj (w z) * (Real.exp (-φ z) : ℂ) ∂μ =
      -∫ z, u z * (conj (conjWirtingerDeriv w z (X z)) +
        LinearMap.trace ℂ V (wirtingerDeriv X z) * conj (w z)) * (Real.exp (-φ z) : ℂ) ∂μ := by
  set b := Module.finBasis ℂ V
  set ψ : V → ℂ := fun y ↦ (φ y : ℂ)
  set E : V → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  -- The coordinates of `X` in the basis `b`, and the functions `conj Xₖ * w`.
  set C : Fin (Module.finrank ℂ V) → V → ℂ := fun k y ↦ b.coord k (X y)
  set W : Fin (Module.finrank ℂ V) → V → ℂ := fun k y ↦ conj (C k y) * w y
  have hC (k) : ContDiff ℝ 1 (C k) :=
    ((LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ).contDiff.comp hX
  have hcC (k) : ContDiff ℝ 1 (fun y ↦ conj (C k y)) := conjCLE.contDiff.comp (hC k)
  have hW (k) : ContDiff ℝ 1 (W k) := (hcC k).mul hw
  have hψ : ContDiff ℝ 1 ψ := ofRealCLM.contDiff.comp hφ
  have hXz (z : V) : X z = ∑ k, C k z • b k := (b.sum_repr (X z)).symm
  have hdW (k) (z : V) : conjWirtingerDeriv (W k) z (b k) =
      conj (wirtingerDeriv (C k) z (b k)) * w z + conj (C k z) * conjWirtingerDeriv w z (b k) := by
    have hm := conjWirtingerDeriv_smul_apply ((hcC k).differentiable one_ne_zero z)
      (hw.differentiable one_ne_zero z) (b k)
    simp only [smul_eq_mul] at hm
    simp only [W, hm, conjWirtingerDeriv_conj_comp_apply]
    ring
  -- Continuity, and integrability from the compact support of `u` or of `w`.
  have hEc : Continuous E := continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  obtain ⟨K, hK, hKu⟩ : ∃ K, IsCompact K ∧
      ((∀ z ∉ K, z ∉ tsupport u) ∨ (∀ z ∉ K, z ∉ tsupport w)) := by
    rcases h with h | h
    · exact ⟨_, h, .inl fun _ ↦ id⟩
    · exact ⟨_, h, .inr fun _ ↦ id⟩
  have hI (F : V → ℂ) (hF : Continuous F) (h0 : ∀ z, z ∉ K → F z = 0) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  set P : Fin (Module.finrank ℂ V) → V → ℂ := fun k z ↦
    (wirtingerDeriv u z (b k) - wirtingerDeriv ψ z (b k) * u z) * conj (W k z) * E z
  set Q : Fin (Module.finrank ℂ V) → V → ℂ := fun k z ↦
    u z * conj (conjWirtingerDeriv (W k) z (b k)) * E z
  have hPi (k) : Integrable (P k) μ := by
    refine hI _ ?_ fun z hz ↦ ?_
    · exact (((hu.continuous_wirtingerDeriv_apply _).sub
        ((hψ.continuous_wirtingerDeriv_apply _).mul hu.continuous)).mul
        (continuous_conj.comp (hW k).continuous)).mul hEc
    · rcases hKu with h | h
      · simp [P, image_eq_zero_of_notMem_tsupport (h z hz),
          wirtingerDeriv_of_notMem_tsupport (h z hz)]
      · simp [P, W, image_eq_zero_of_notMem_tsupport (h z hz)]
  have hQi (k) : Integrable (Q k) μ := by
    refine hI _ ?_ fun z hz ↦ ?_
    · exact (hu.continuous.mul
        (continuous_conj.comp ((hW k).continuous_conjWirtingerDeriv_apply _))).mul hEc
    · rcases hKu with h | h
      · simp [Q, image_eq_zero_of_notMem_tsupport (h z hz)]
      · simp [Q, hdW, image_eq_zero_of_notMem_tsupport (h z hz),
          conjWirtingerDeriv_of_notMem_tsupport (h z hz)]
  have hl : (fun z ↦ (wirtingerDeriv u z (X z) - wirtingerDeriv ψ z (X z) * u z) *
      conj (w z) * E z) = fun z ↦ ∑ k, P k z := by
    ext z
    simp only [P, W, hXz z, map_sum, map_smul, smul_eq_mul, map_mul, conj_conj,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hr : (fun z ↦ u z * (conj (conjWirtingerDeriv w z (X z)) +
      LinearMap.trace ℂ V (wirtingerDeriv X z) * conj (w z)) * E z) =
      fun z ↦ ∑ k, Q k z := by
    ext z
    rw [trace_wirtingerDeriv_eq_sum b (hX.differentiable one_ne_zero z)]
    simp only [Q, hdW, hXz z, map_sum, map_smulₛₗ, smul_eq_mul, map_add, map_mul, conj_conj,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hl, hr, integral_finsetSum _ fun k _ ↦ hPi k, integral_finsetSum _ fun k _ ↦ hQi k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg hφ hu (hW k) (h.imp_right fun hw ↦
      hw.mul_left) (b k)

/-- **Weighted integration by parts along a vector field, for data that is `C¹` on an open
set.** Let `D ⊆ V` be open, let the weight `φ`, the vector field `X` and the functions `u`, `w`
be of class `C¹` on `D`, and let `u` have compact support contained in `D`. Then, with the
notation of `SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul`,
`∫ δ_X u * conj w * e^{-φ} = -∫ u * (conj (∂̄_{X} w) + (div X) * conj w) * e^{-φ}`, both
integrals taken over all of `V`. Nothing is assumed of `φ`, `X`, `w` off `D`: both integrands
vanish off `tsupport u`. -/
theorem integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn
    {u w : V → ℂ} {φ : V → ℝ} {X : V → V} {D : Set V} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 1 φ D) (hX : ContDiffOn ℝ 1 X D) (hu : ContDiffOn ℝ 1 u D)
    (hw : ContDiffOn ℝ 1 w D) (hcu : HasCompactSupport u) (huD : tsupport u ⊆ D) :
    ∫ z, (wirtingerDeriv u z (X z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X z) * u z) *
        conj (w z) * (Real.exp (-φ z) : ℂ) ∂μ =
      -∫ z, u z * (conj (conjWirtingerDeriv w z (X z)) +
        LinearMap.trace ℂ V (wirtingerDeriv X z) * conj (w z)) * (Real.exp (-φ z) : ℂ) ∂μ := by
  -- Multiply `φ`, `X` and `w` by a cutoff `χ` that is `1` near `tsupport u`, with support in `D`.
  obtain ⟨χ, hχ, -, hχ1, -, hχD⟩ := hcu.isCompact.exists_contDiff_cutoff hD huD
  have hχ' : ContDiffOn ℝ 1 χ D := (hχ.of_le (by norm_num)).contDiffOn
  have key := integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul (μ := μ)
    (hφ.contDiff_smul_of_tsupport_subset hD hχ' hχD)
    (hX.contDiff_smul_of_tsupport_subset hD hχ' hχD) (hu.contDiff_of_tsupport_subset hD huD)
    (hw.contDiff_smul_of_tsupport_subset hD hχ' hχD) (.inl hcu)
  -- Near a point of `tsupport u` the new data agree with the old, and so do their derivatives.
  have hev {z : V} (hz : z ∈ tsupport u) : ∀ᶠ y in nhds z, χ y = 1 :=
    mem_interior_iff_mem_nhds.1 (hχ1 hz)
  have hφz {z : V} (hz : z ∈ tsupport u) :
      wirtingerDeriv (fun y ↦ ((χ y • φ y : ℝ) : ℂ)) z = wirtingerDeriv (fun y ↦ (φ y : ℂ)) z :=
    Filter.EventuallyEq.wirtingerDeriv_eq ((hev hz).mono fun y hy ↦ by simp [hy])
  have hXz {z : V} (hz : z ∈ tsupport u) :
      wirtingerDeriv (fun y ↦ χ y • X y) z = wirtingerDeriv X z :=
    Filter.EventuallyEq.wirtingerDeriv_eq ((hev hz).mono fun y hy ↦ by simp [hy])
  have hwz {z : V} (hz : z ∈ tsupport u) :
      conjWirtingerDeriv (fun y ↦ χ y • w y) z = conjWirtingerDeriv w z :=
    Filter.EventuallyEq.conjWirtingerDeriv_eq ((hev hz).mono fun y hy ↦ by simp [hy])
  -- Off `tsupport u`, both integrands vanish.
  have h₁ : (fun z ↦ (wirtingerDeriv u z (X z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X z) *
      u z) * conj (w z) * (Real.exp (-φ z) : ℂ)) = fun z ↦
      (wirtingerDeriv u z (χ z • X z) - wirtingerDeriv (fun y ↦ ((χ y • φ y : ℝ) : ℂ)) z
        (χ z • X z) * u z) * conj (χ z • w z) * (Real.exp (-(χ z • φ z)) : ℂ) := by
    ext z
    by_cases hz : z ∈ tsupport u
    · rw [hφz hz]; simp [(hev hz).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz, wirtingerDeriv_of_notMem_tsupport hz]
  have h₂ : (fun z ↦ u z * (conj (conjWirtingerDeriv w z (X z)) +
      LinearMap.trace ℂ V (wirtingerDeriv X z) * conj (w z)) * (Real.exp (-φ z) : ℂ)) = fun z ↦
      u z * (conj (conjWirtingerDeriv (fun y ↦ χ y • w y) z (χ z • X z)) +
        LinearMap.trace ℂ V (wirtingerDeriv (fun y ↦ χ y • X y) z) * conj (χ z • w z)) *
        (Real.exp (-(χ z • φ z)) : ℂ) := by
    ext z
    by_cases hz : z ∈ tsupport u
    · rw [hXz hz, hwz hz]; simp [(hev hz).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [h₁, h₂]
  exact key

omit [FiniteDimensional ℂ V] [μ.IsAddHaarMeasure] in
/-- The left integrand of
`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn`,
`δ_X u * conj w * e^{-φ}`, is integrable for a measure finite on compact sets, when `φ`, `u` and
`w` are `C¹` and `X` continuous on an open set `D` containing the compact support of `u`. -/
theorem integrable_wirtingerDeriv_sub_mul_conj_mul_exp_of_contDiffOn [IsFiniteMeasureOnCompacts μ]
    {u w : V → ℂ} {φ : V → ℝ} {X : V → V} {D : Set V} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 1 φ D) (hX : ContinuousOn X D) (hu : ContDiffOn ℝ 1 u D)
    (hw : ContDiffOn ℝ 1 w D) (hcu : HasCompactSupport u) (huD : tsupport u ⊆ D) :
    Integrable (fun z ↦ (wirtingerDeriv u z (X z) -
      wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X z) * u z) * conj (w z) *
        (Real.exp (-φ z) : ℂ)) μ := by
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ by_contra fun h ↦ hz ?_).1
    (ContinuousOn.integrableOn_compact hcu ?_)
  · simp [image_eq_zero_of_notMem_tsupport h, wirtingerDeriv_of_notMem_tsupport h]
  · refine ContinuousOn.mono ?_ huD
    exact (((hu.continuousOn_wirtingerDeriv_apply_of_isOpen hD hX).sub
      (((ofRealCLM.contDiff.comp_contDiffOn hφ).continuousOn_wirtingerDeriv_apply_of_isOpen hD
        hX).mul hu.continuousOn)).mul (continuous_conj.comp_continuousOn hw.continuousOn)).mul
      (continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg))

omit [FiniteDimensional ℂ V] [μ.IsAddHaarMeasure] in
/-- The right integrand of
`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn`,
`u * (conj (∂̄_X w) + div X * conj w) * e^{-φ}`, is integrable for a measure finite on compact
sets, when `φ`, `X` and `w` are `C¹` and `u` continuous on an open set `D` containing the
compact support of `u`. -/
theorem integrable_mul_conj_conjWirtingerDeriv_add_trace_mul_exp_of_contDiffOn
    [IsFiniteMeasureOnCompacts μ] {u w : V → ℂ} {φ : V → ℝ} {X : V → V} {D : Set V}
    (hD : IsOpen D) (hφ : ContinuousOn φ D) (hX : ContDiffOn ℝ 1 X D) (hu : ContinuousOn u D)
    (hw : ContDiffOn ℝ 1 w D) (hcu : HasCompactSupport u) (huD : tsupport u ⊆ D) :
    Integrable (fun z ↦ u z * (conj (conjWirtingerDeriv w z (X z)) +
      LinearMap.trace ℂ V (wirtingerDeriv X z) * conj (w z)) * (Real.exp (-φ z) : ℂ)) μ := by
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ by_contra fun h ↦ hz ?_).1
    (ContinuousOn.integrableOn_compact hcu ?_)
  · simp [image_eq_zero_of_notMem_tsupport h]
  · refine ContinuousOn.mono ?_ huD
    exact (hu.mul ((continuous_conj.comp_continuousOn
      (hw.continuousOn_conjWirtingerDeriv_apply_of_isOpen hD hX.continuousOn)).add
        ((hX.continuousOn_trace_wirtingerDeriv_of_isOpen hD).mul
          (continuous_conj.comp_continuousOn hw.continuousOn)))).mul
      (continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg))


/-- **The weighted pairing of two twisted derivatives along vector fields.** Let `φ` be a real
`C²` weight, `u` a compactly supported `C¹` function, `w` a `C²` function, `X` a `C¹` and `Y` a
`C²` vector field on `V`. Write `δ_Z f = ∂_Z f - (∂_Z φ) f` with `∂_Z f (z) = ∂f(z) (Z z)`,
`∂̄_Z f (z) = ∂̄f(z) (Z z)`, `div Z (z)` for the complex trace of `∂Z(z)`, and
`V₁ = ∂̄_X Y`, `V₂ = ∂̄_Y X`. Then
`∫ δ_X u * conj (δ_Y w) * e^{-φ} = ∫ (conj L(X, Y) * u * conj w + ∂̄_Y u * conj (∂̄_X w)) * e^{-φ}
  + ∫ (conj (div Y) * u * conj (∂̄_X w) + u * conj (∂̄_{V₂} w) + ∂̄_{V₁} u * conj w
    + conj (div V₁) * u * conj w - div X * u * conj (δ_Y w)) * e^{-φ}`,
where `L(X, Y)` is `leviForm φ z (X z) (Y z)`. The coefficients of the second integral involve
the first derivatives of `X`, `Y` and `V₁`, but no derivative of `φ` other than through `δ_Y`.
For constant fields each of its terms vanishes, which leaves
`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq`. -/
theorem integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq_add {u w : V → ℂ}
    {φ : V → ℝ} {X Y : V → V} (hφ : ContDiff ℝ 2 φ) (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 2 Y)
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (hw : ContDiff ℝ 2 w) :
    ∫ z, (wirtingerDeriv u z (X z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X z) * u z) *
        conj (wirtingerDeriv w z (Y z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Y z) * w z) *
        (Real.exp (-φ z) : ℂ) ∂μ =
      ∫ z, (conj (leviForm φ z (X z) (Y z)) * u z * conj (w z) +
        conjWirtingerDeriv u z (Y z) * conj (conjWirtingerDeriv w z (X z))) *
        (Real.exp (-φ z) : ℂ) ∂μ +
      ∫ z, weightedPairingRemainder φ X Y u w z * (Real.exp (-φ z) : ℂ) ∂μ := by
  set ψ : V → ℂ := fun y ↦ (φ y : ℂ)
  set E : V → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  set V₁ : V → V := fun z ↦ conjWirtingerDeriv Y z (X z)
  set D : V → ℂ := fun z ↦ wirtingerDeriv w z (Y z) - wirtingerDeriv ψ z (Y z) * w z
  set A : V → ℂ := fun z ↦ conjWirtingerDeriv w z (X z)
  set T : V → ℂ := fun z ↦ wirtingerDeriv A z (Y z) - wirtingerDeriv ψ z (Y z) * A z
  set G : V → ℂ := fun z ↦ wirtingerDeriv w z (V₁ z) - wirtingerDeriv ψ z (V₁ z) * w z
  set B : V → ℂ := fun z ↦ conjWirtingerDeriv w z (conjWirtingerDeriv X z (Y z))
  set L : V → ℂ := fun z ↦ leviForm φ z (X z) (Y z)
  set dX : V → ℂ := fun z ↦ LinearMap.trace ℂ V (wirtingerDeriv X z)
  set dY : V → ℂ := fun z ↦ LinearMap.trace ℂ V (wirtingerDeriv Y z)
  set dV : V → ℂ := fun z ↦ LinearMap.trace ℂ V (wirtingerDeriv V₁ z)
  -- Regularity.
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hY1 : ContDiff ℝ 1 Y := hY.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hψ : ContDiff ℝ 2 ψ := ofRealCLM.contDiff.comp hφ
  have hV₁ : ContDiff ℝ 1 V₁ := hY.conjWirtingerDeriv_apply_of_contDiff (by norm_num) hX
  have hA : ContDiff ℝ 1 A := hw.conjWirtingerDeriv_apply_of_contDiff (by norm_num) hX
  have hD : ContDiff ℝ 1 D := (hw.wirtingerDeriv_apply_of_contDiff (by norm_num) hY1).sub
    ((hψ.wirtingerDeriv_apply_of_contDiff (by norm_num) hY1).mul hw1)
  have hdiv {Z : V → V} (hZ : ContDiff ℝ 1 Z) :
      Continuous fun z ↦ LinearMap.trace ℂ V (wirtingerDeriv Z z) :=
    hZ.continuous_trace_wirtingerDeriv le_rfl
  have hEc : Continuous E := continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hLc : Continuous L := hφ.continuous_leviForm_apply_of_continuous hX.continuous hY.continuous
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have huX := hu.continuous_wirtingerDeriv_apply_of_continuous hX.continuous
  have hψX := hψ1.continuous_wirtingerDeriv_apply_of_continuous hX.continuous
  have hDX := hD.continuous_conjWirtingerDeriv_apply_of_continuous hX.continuous
  have huY := hu.continuous_conjWirtingerDeriv_apply_of_continuous hY.continuous
  have huV := hu.continuous_conjWirtingerDeriv_apply_of_continuous hV₁.continuous
  have hT : Continuous T := (hA.continuous_wirtingerDeriv_apply_of_continuous hY.continuous).sub
    ((hψ1.continuous_wirtingerDeriv_apply_of_continuous hY.continuous).mul hA.continuous)
  have hG : Continuous G := (hw1.continuous_wirtingerDeriv_apply_of_continuous hV₁.continuous).sub
    ((hψ1.continuous_wirtingerDeriv_apply_of_continuous hV₁.continuous).mul hw1.continuous)
  have hdV := hdiv hV₁
  have hDc := hD.continuous
  have hAc := hA.continuous
  have huc' := hu.continuous
  have hwc := hw.continuous
  -- Everything below vanishes off the support of `u`.
  have hI (F : V → ℂ) (hF : Continuous F) (h0 : ∀ z, z ∉ tsupport u → F z = 0) :
      Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro huc h0)
  have h0 {z : V} (hz : z ∉ tsupport u) (v : V) :
      u z = 0 ∧ wirtingerDeriv u z v = 0 ∧ conjWirtingerDeriv u z v = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, by simp [wirtingerDeriv_of_notMem_tsupport hz],
      by simp [conjWirtingerDeriv_of_notMem_tsupport hz]⟩
  -- Integration by parts along `X` against `δ_Y w`, along `Y` against `∂̄_X w` and along `V₁`
  -- against `w`, each written as the vanishing of an integral `∫ P`.
  have hP {a b : V → ℂ} (ha : Integrable a μ) (hb : Integrable b μ)
      (h : ∫ z, a z ∂μ = -∫ z, b z ∂μ) : ∫ z, (a z + b z) ∂μ = 0 := by
    rw [integral_add ha hb, h, neg_add_cancel]
  set P₁ : V → ℂ := fun z ↦
    (wirtingerDeriv u z (X z) - wirtingerDeriv ψ z (X z) * u z) * conj (D z) * E z +
      u z * (conj (conjWirtingerDeriv D z (X z)) + dX z * conj (D z)) * E z
  set P₂ : V → ℂ := fun z ↦ T z * conj (u z) * E z +
    A z * (conj (conjWirtingerDeriv u z (Y z)) + dY z * conj (u z)) * E z
  set P₃ : V → ℂ := fun z ↦ G z * conj (u z) * E z +
    w z * (conj (conjWirtingerDeriv u z (V₁ z)) + dV z * conj (u z)) * E z
  have h₁ : ∫ z, P₁ z ∂μ = 0 := hP
    (hI _ (by fun_prop) fun z hz ↦ by simp [(h0 hz (X z)).1, (h0 hz (X z)).2.1])
    (hI _ (by fun_prop) fun z hz ↦ by simp [(h0 hz 0).1])
    (integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul hφ1 hX hu hD (.inl huc))
  have h₂ : ∫ z, P₂ z ∂μ = 0 := hP
    (hI _ (by fun_prop) fun z hz ↦ by simp [(h0 hz 0).1])
    (hI _ (by fun_prop) fun z hz ↦ by simp [(h0 hz 0).1, (h0 hz (Y z)).2.2])
    (integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul hφ1 hY1 hA hu (.inr huc))
  have h₃ : ∫ z, P₃ z ∂μ = 0 := hP
    (hI _ (by fun_prop) fun z hz ↦ by simp [(h0 hz 0).1])
    (hI _ (by fun_prop) fun z hz ↦ by simp [(h0 hz 0).1, (h0 hz (V₁ z)).2.2])
    (integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul hφ1 hV₁ hw1 hu (.inr huc))
  -- The commutator of `δ_Y` and `∂̄_X`, and the pointwise identity it gives.
  have hc (z : V) : T z - conjWirtingerDeriv D z (X z) = L z * w z - G z + B z :=
    wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_eq_leviForm_mul_sub_add
      hw.contDiffAt hφ.contDiffAt (hX.differentiable one_ne_zero z)
      (hY1.differentiable one_ne_zero z)
  have hEr (z : V) : conj (E z) = E z := conj_ofReal _
  set M : V → ℂ := fun z ↦
    (conj (L z) * u z * conj (w z) + conjWirtingerDeriv u z (Y z) * conj (A z)) * E z
  set R : V → ℂ := fun z ↦ (conj (dY z) * u z * conj (A z) + u z * conj (B z) +
    conjWirtingerDeriv u z (V₁ z) * conj (w z) + conj (dV z) * u z * conj (w z) -
    dX z * u z * conj (D z)) * E z
  have key (z : V) : (wirtingerDeriv u z (X z) - wirtingerDeriv ψ z (X z) * u z) * conj (D z) *
      E z = M z + R z + (P₁ z - conj (P₂ z) - conj (P₃ z)) := by
    have h := congrArg conj (hc z)
    simp only [map_sub, map_add, map_mul] at h
    simp only [M, R, P₁, P₂, P₃, map_add, map_mul, conj_conj, hEr]
    linear_combination (u z * E z) * h
  have hMi : Integrable M μ := hI _ (by fun_prop) fun z hz ↦ by
    simp [M, (h0 hz 0).1, (h0 hz (Y z)).2.2]
  have hR (z : V) : weightedPairingRemainder φ X Y u w z * (Real.exp (-φ z) : ℂ) = R z := by
    rw [weightedPairingRemainder_def]
  have hRi : Integrable R μ :=
    hI _ (((continuous_weightedPairingRemainder hφ1 hX hY hu hw1).mul hEc).congr hR) fun z hz ↦ by
    simp [R, (h0 hz 0).1, (h0 hz (V₁ z)).2.2]
  have hP₁i : Integrable P₁ μ := hI _ (by fun_prop) fun z hz ↦ by
    simp [P₁, (h0 hz (X z)).1, (h0 hz (X z)).2.1]
  have hP₂i : Integrable (fun z ↦ conj (P₂ z)) μ := hI _ (by fun_prop) fun z hz ↦ by
    simp [P₂, (h0 hz 0).1, (h0 hz (Y z)).2.2]
  have hP₃i : Integrable (fun z ↦ conj (P₃ z)) μ := hI _ (by fun_prop) fun z hz ↦ by
    simp [P₃, (h0 hz 0).1, (h0 hz (V₁ z)).2.2]
  have hP₁₂i : Integrable (fun z ↦ P₁ z - conj (P₂ z)) μ := hP₁i.sub hP₂i
  have hPi' : Integrable (fun z ↦ P₁ z - conj (P₂ z) - conj (P₃ z)) μ := hP₁₂i.sub hP₃i
  have hMRi : Integrable (fun z ↦ M z + R z) μ := hMi.add hRi
  have hPi : ∫ z, (P₁ z - conj (P₂ z) - conj (P₃ z)) ∂μ = 0 := by
    rw [integral_sub hP₁₂i hP₃i, integral_sub hP₁i hP₂i, integral_conj, integral_conj,
      h₁, h₂, h₃, map_zero, sub_zero, sub_zero]
  calc _ = ∫ z, (M z + R z + (P₁ z - conj (P₂ z) - conj (P₃ z))) ∂μ :=
        integral_congr_ae (.of_forall key)
    _ = _ := by
      simp only [hR]
      rw [integral_add hMRi hPi', integral_add hMi hRi, hPi, add_zero]

/-- **The weighted pairing of two twisted derivatives.** Let `φ` be a real `C²` weight, `u` a
compactly supported `C¹` function and `w` a `C²` function, and write `δₑ u = ∂ₑ u - (∂ₑ φ) u`.
For any two directions `e` and `v`,
`∫ δₑu * conj (δᵥw) * e^{-φ} = ∫ (conj L(e, v) * u * conj w + ∂̄ᵥu * conj (∂̄ₑw)) * e^{-φ}`,
where `L = leviForm φ z`, so that `L(e, v) = ∂ᵥ ∂̄ₑ φ`. -/
theorem integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq {u w : V → ℂ}
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hw : ContDiff ℝ 2 w) (e v : V) :
    ∫ z, (wirtingerDeriv u z e - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z e * u z) *
        conj (wirtingerDeriv w z v - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z v * w z) *
        (Real.exp (-φ z) : ℂ) ∂μ =
      ∫ z, (conj (leviForm φ z e v) * u z * conj (w z) +
        conjWirtingerDeriv u z v * conj (conjWirtingerDeriv w z e)) *
        (Real.exp (-φ z) : ℂ) ∂μ := by
  simpa using integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq_add (μ := μ)
    (X := fun _ ↦ e) (Y := fun _ ↦ v) hφ contDiff_const contDiff_const hu huc hw

/-- **The weighted Kohn–Morrey–Hörmander identity for a family of vector fields.** Let
`X = (X j)` be a family of `C²` vector fields on `V`, indexed by a finite linear order and not
necessarily a frame, `φ` a real `C²` weight, and `f = (f j)` a family of `C²` compactly supported
functions. Write `δⱼ u = ∂_{X j} u - (∂_{X j} φ) u` for the twisted derivative along `X j` and
`∂̄ₖ u = ∂̄u(·) (X k ·)`. Then, against `e^{-φ} μ`,
`∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ} = ∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ}
  + Re ∑ⱼₖ Rⱼₖ`,
where `L = leviForm φ z`, `ξ = ∑ⱼ fⱼ(z) • X j z`, and `Rⱼₖ = ∫ rⱼₖ e^{-φ}` is the
lower-order term of
`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq_add` for
`u = fⱼ`, `w = fₖ` and the fields `X j`, `X k`, with integrand
`rⱼₖ = SymplecticGeometry.weightedPairingRemainder φ (X j) (X k) (f j) (f k)`.
For constant fields every `Rⱼₖ` vanishes, which gives
`SymplecticGeometry.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq`. -/
theorem integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add {ι : Type*} [Fintype ι]
    [LinearOrder ι] {X : ι → V → V} (hX : ∀ j, ContDiff ℝ 2 (X j)) {φ : V → ℝ}
    (hφ : ContDiff ℝ 2 φ) {f : ι → V → ℂ} (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) :
    ∫ z, (‖∑ j, (wirtingerDeriv (f j) z (X j z) -
          wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 +
        ∑ j, ∑ k with j < k,
          ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
        Real.exp (-φ z) ∂μ =
      ∫ z, ((leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re +
        ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) * Real.exp (-φ z) ∂μ +
      (∑ j, ∑ k, ∫ z, weightedPairingRemainder φ (X j) (X k) (f j) (f k) z *
        (Real.exp (-φ z) : ℂ) ∂μ).re := by
  set ψ : V → ℂ := fun y ↦ (φ y : ℂ)
  set E : V → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  set D : ι → V → ℂ := fun j z ↦
    wirtingerDeriv (f j) z (X j z) - wirtingerDeriv ψ z (X j z) * f j z
  set A : ι → ι → V → ℂ := fun j k z ↦ conjWirtingerDeriv (f j) z (X k z)
  set L : ι → ι → V → ℂ := fun j k z ↦ leviForm φ z (X j z) (X k z)
  set R : ι → ι → ℂ := fun j k ↦
    ∫ z, weightedPairingRemainder φ (X j) (X k) (f j) (f k) z * E z ∂μ
  -- Regularity.
  have hψ : ContDiff ℝ 2 ψ := ofRealCLM.contDiff.comp hφ
  have hX1 (j : ι) : ContDiff ℝ 1 (X j) := (hX j).of_le (by norm_num)
  have hA (j k : ι) : ContDiff ℝ 1 (A j k) :=
    (hf j).conjWirtingerDeriv_apply_of_contDiff (by norm_num) (hX1 k)
  have hD (k : ι) : ContDiff ℝ 1 (D k) :=
    ((hf k).wirtingerDeriv_apply_of_contDiff (by norm_num) (hX1 k)).sub
      ((hψ.wirtingerDeriv_apply_of_contDiff (by norm_num) (hX1 k)).mul
        ((hf k).of_le (by norm_num)))
  have hEc : Continuous E := continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hLc (j k : ι) : Continuous (L j k) :=
    hφ.continuous_leviForm_apply_of_continuous (hX j).continuous (hX k).continuous
  -- Everything below vanishes off the union of the supports of the `f j`.
  have hI (F : V → ℂ) (hF : Continuous F) (h0 : ∀ z, (∀ j, z ∉ tsupport (f j)) → F z = 0) :
      Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_iUnion fun j ↦ hfc j) fun z hz ↦ h0 z (by simpa using hz))
  have hv (z : V) (hz : ∀ j, z ∉ tsupport (f j)) (j : ι) (v : V) :
      f j z = 0 ∧ wirtingerDeriv (f j) z v = 0 ∧ conjWirtingerDeriv (f j) z v = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (hz j), by simp [wirtingerDeriv_of_notMem_tsupport (hz j)],
      by simp [conjWirtingerDeriv_of_notMem_tsupport (hz j)]⟩
  -- The leading integrand of `∫ δⱼ fⱼ conj (δₖ fₖ) e^{-φ}` after integrating by parts.
  set P : ι → ι → V → ℂ := fun j k z ↦
    (conj (L j k z) * f j z * conj (f k z) + A j k z * conj (A k j z)) * E z
  have hPi (j k : ι) : Integrable (P j k) μ :=
    hI _ (by fun_prop) fun z hz ↦ by simp [P, A, (hv z hz j 0).1, (hv z hz j (X k z)).2.2]
  have hstep (j k : ι) : ∫ z, D j z * conj (D k z) * E z ∂μ = ∫ z, P j k z ∂μ + R j k :=
    integral_wirtingerDeriv_sub_mul_conj_wirtingerDeriv_sub_mul_exp_eq_add hφ (hX1 j) (hX k)
      ((hf j).of_le (by norm_num)) (hfc j) (hf k)
  -- Summing over `j` and `k`.
  have hDi (j k : ι) : Integrable (fun z ↦ D j z * conj (D k z) * E z) μ :=
    hI _ (by fun_prop) fun z hz ↦ by simp [D, (hv z hz j (X j z)).1, (hv z hz j (X j z)).2.1]
  have hDs (j : ι) : Integrable (fun z ↦ ∑ k, D j z * conj (D k z) * E z) μ :=
    integrable_finsetSum _ fun k _ ↦ hDi j k
  have hPs (j : ι) : Integrable (fun z ↦ ∑ k, P j k z) μ :=
    integrable_finsetSum _ fun k _ ↦ hPi j k
  have hDss : Integrable (fun z ↦ ∑ j, ∑ k, D j z * conj (D k z) * E z) μ :=
    integrable_finsetSum _ fun j _ ↦ hDs j
  have hPss : Integrable (fun z ↦ ∑ j, ∑ k, P j k z) μ :=
    integrable_finsetSum _ fun j _ ↦ hPs j
  have hS : ∫ z, ∑ j, ∑ k, D j z * conj (D k z) * E z ∂μ =
      ∫ z, ∑ j, ∑ k, P j k z ∂μ + ∑ j, ∑ k, R j k := by
    rw [integral_finsetSum _ fun j _ ↦ hDs j, integral_finsetSum _ fun j _ ↦ hPs j,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hDi j k, integral_finsetSum _ fun k _ ↦ hPi j k,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hstep j k
  set Q : V → ℂ := fun z ↦ ((∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2 : ℝ) : ℂ) * E z
  have hQi : Integrable Q μ :=
    hI _ (by fun_prop) fun z hz ↦ by simp [Q, A, (hv z hz _ _).2.2]
  have hsq (a : ℂ) : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * conj a := by rw [ofReal_pow, mul_conj']
  -- The left side, pointwise.
  have hl (z : V) : (((‖∑ j, D j z‖ ^ 2 + ∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2) *
      Real.exp (-φ z) : ℝ) : ℂ) = ∑ j, ∑ k, D j z * conj (D k z) * E z + Q z := by
    rw [ofReal_mul, ofReal_add, hsq, map_sum, Finset.sum_mul_sum, add_mul]
    simp only [Q, E, Finset.sum_mul]
  -- The leading terms of the right side, pointwise.
  have hr (z : V) : ∑ j, ∑ k, P j k z + Q z =
      ((((leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re +
        ∑ j, ∑ k, ‖A j k z‖ ^ 2) * Real.exp (-φ z) : ℝ) : ℂ) := by
    have hQ : Q z = (∑ j, ∑ k, ((‖A j k z‖ ^ 2 : ℝ) : ℂ) -
        ∑ j, ∑ k, A j k z * conj (A k j z)) * E z := by
      simp only [Q, ofReal_sum, hsq, ← star_def,
        Finset.sum_sum_lt_sub_swap_mul_star_sub_swap _ fun j k ↦ A j k z]
    rw [hQ, ofReal_mul, ofReal_add, ofReal_re_leviForm_sum_smul_sum_smul hφ.contDiffAt, ofReal_sum]
    simp only [P, ofReal_sum, Finset.sum_add_distrib, Finset.sum_mul, sub_mul, add_mul]
    ring
  have hc : ((∫ z, (‖∑ j, D j z‖ ^ 2 + ∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2) *
      Real.exp (-φ z) ∂μ : ℝ) : ℂ) =
      ((∫ z, ((leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re +
        ∑ j, ∑ k, ‖A j k z‖ ^ 2) * Real.exp (-φ z) ∂μ : ℝ) : ℂ) + ∑ j, ∑ k, R j k := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    calc _ = ∫ z, (∑ j, ∑ k, D j z * conj (D k z) * E z + Q z) ∂μ :=
          integral_congr_ae (.of_forall hl)
      _ = ∫ z, (∑ j, ∑ k, P j k z + Q z) ∂μ + ∑ j, ∑ k, R j k := by
          rw [integral_add hDss hQi, integral_add hPss hQi, hS]; ring
      _ = _ := by rw [integral_congr_ae (.of_forall hr)]
  have h := congrArg re hc
  rwa [ofReal_re, add_re, ofReal_re] at h

/-- **The weighted Kohn–Morrey–Hörmander identity.** Let `b = (b j)` be a family of vectors of
`V`, indexed by a finite linear order and not necessarily a basis, `φ` a real `C²` weight, and
`f = (f j)` a family of `C²` compactly supported functions. Write
`δⱼ u = ∂_{b j} u - (∂_{b j} φ) u` for the twisted derivative and `∂̄ₖ = ∂̄_{b k}`. Then, against
`e^{-φ} μ`,
`∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ} = ∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ}`,
where `L = leviForm φ z` and `ξ = ∑ⱼ fⱼ(z) • b j`. For a basis `b`, `f` is a `(0,1)`-form with
coefficients `fⱼ` and `ξ` the vector with coordinates `fⱼ(z)`. This is the case of constant
fields of `SymplecticGeometry.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add`. -/
theorem integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : ι → V) {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) {f : ι → V → ℂ}
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (hfc : ∀ j, HasCompactSupport (f j)) :
    ∫ z, (‖∑ j, (wirtingerDeriv (f j) z (b j) -
          wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (b j) * f j z)‖ ^ 2 +
        ∑ j, ∑ k with j < k,
          ‖conjWirtingerDeriv (f k) z (b j) - conjWirtingerDeriv (f j) z (b k)‖ ^ 2) *
        Real.exp (-φ z) ∂μ =
      ∫ z, ((leviForm φ z (∑ j, f j z • b j) (∑ j, f j z • b j)).re +
        ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (b k)‖ ^ 2) * Real.exp (-φ z) ∂μ := by
  simpa using integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add (μ := μ)
    (X := fun j _ ↦ b j) (fun _ ↦ contDiff_const) hφ hf hfc

end IntegrationByParts

section LowerOrder

variable [FiniteDimensional ℂ V]

/-- **A pointwise bound for the lower-order terms of the weighted identity along a frame.** Let
`X = (X j)` be a family of `C²` vector fields on `V`, indexed by a finite type with as many
elements as `finrank ℂ V`, and `K ⊆ V` a compact set at each point of which the vectors `X j z`
are linearly independent, so form a basis of `V`. With `div Z` the complex trace of `∂Z`,
`∂̄ₖ u = ∂̄u(·) (X k ·)` and `δⱼ u = ∂_{X j} u - (∂_{X j} φ) u`, let
`rⱼₖ(z) = SymplecticGeometry.weightedPairingRemainder φ (X j) (X k) (f j) (f k) z`, the
integrand, without the factor `e^{-φ}`, of the lower-order term `Rⱼₖ` of
`SymplecticGeometry.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add`.
Then there is `C ≥ 0`, depending only on `X` and `K`, such that for every weight `φ`,
all functions `fⱼ` and every `z ∈ K`,
`‖∑ⱼₖ rⱼₖ(z)‖ ≤ C (∑ⱼ ‖fⱼ z‖) (∑ⱼ ‖fⱼ z‖ + ‖∑ⱼ δⱼ fⱼ z‖ + ∑ⱼₖ ‖∂̄ₖ fⱼ z‖)`.
No regularity of `φ` or of the `fⱼ` is assumed: at `z` the terms are algebraic in the values
there of `fⱼ`, `∂̄fⱼ` and `δₖ fₖ`. -/
theorem exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent {ι : Type*}
    [Fintype ι] {X : ι → V → V} (hX : ∀ j, ContDiff ℝ 2 (X j)) {K : Set V} (hK : IsCompact K)
    (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
    (hcard : Fintype.card ι = Module.finrank ℂ V) :
    ∃ C ≥ 0, ∀ (φ : V → ℝ) (f : ι → V → ℂ), ∀ z ∈ K,
      ‖∑ j, ∑ k, weightedPairingRemainder φ (X j) (X k) (f j) (f k) z‖ ≤
        C * (∑ j, ‖f j z‖) * (∑ j, ‖f j z‖ +
          ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
            wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ +
          ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖) := by
  -- The coefficients `div X k`, `V = ∂̄_{X j} X k` and `div V` are continuous, so bounded on `K`.
  have hX1 (j : ι) : ContDiff ℝ 1 (X j) := (hX j).of_le (by norm_num)
  have hV (j k : ι) : ContDiff ℝ 1 fun y ↦ conjWirtingerDeriv (X k) y (X j y) :=
    (hX k).conjWirtingerDeriv_apply_of_contDiff (by norm_num) (hX1 j)
  set s : ι → ι → V → ℝ := fun j k z ↦ ‖LinearMap.trace ℂ V (wirtingerDeriv (X k) z)‖ +
    ‖conjWirtingerDeriv (X k) z (X j z)‖ +
    ‖LinearMap.trace ℂ V (wirtingerDeriv (fun y ↦ conjWirtingerDeriv (X k) y (X j y)) z)‖
  have hs (j k : ι) (z : V) : 0 ≤ s j k z := by positivity
  have hg : Continuous fun z ↦ ∑ j, ∑ k, s j k z :=
    continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      (((hX1 k).continuous_trace_wirtingerDeriv le_rfl).norm.add (hV j k).continuous.norm).add
        ((hV j k).continuous_trace_wirtingerDeriv le_rfl).norm
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hsM {z : V} (hz : z ∈ K) (j k : ι) : s j k z ≤ M := by
    refine ((Finset.single_le_sum (fun k _ ↦ hs j k z) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hs j k z)
        (Finset.mem_univ j))).trans ?_
    exact (Real.le_norm_self _).trans ((hM₀ z hz).trans (le_max_left _ _))
  have hdivM {z : V} (hz : z ∈ K) (k : ι) :
      ‖LinearMap.trace ℂ V (wirtingerDeriv (X k) z)‖ ≤ M := by
    have := hsM hz k k
    simp only [s] at this
    linarith [norm_nonneg (conjWirtingerDeriv (X k) z (X k z)),
      norm_nonneg (LinearMap.trace ℂ V
        (wirtingerDeriv (fun y ↦ conjWirtingerDeriv (X k) y (X k y)) z))]
  have hVM {z : V} (hz : z ∈ K) (j k : ι) : ‖conjWirtingerDeriv (X k) z (X j z)‖ ≤ M := by
    have := hsM hz j k
    simp only [s] at this
    linarith [norm_nonneg (LinearMap.trace ℂ V (wirtingerDeriv (X k) z)),
      norm_nonneg (LinearMap.trace ℂ V
        (wirtingerDeriv (fun y ↦ conjWirtingerDeriv (X k) y (X j y)) z))]
  have hdivVM {z : V} (hz : z ∈ K) (j k : ι) :
      ‖LinearMap.trace ℂ V (wirtingerDeriv (fun y ↦ conjWirtingerDeriv (X k) y (X j y)) z)‖ ≤
        M := by
    have := hsM hz j k
    simp only [s] at this
    linarith [norm_nonneg (LinearMap.trace ℂ V (wirtingerDeriv (X k) z)),
      norm_nonneg (conjWirtingerDeriv (X k) z (X j z))]
  -- In the frame, `∂̄` in a direction `v` is at most `C₀ ‖v‖` times the sum of the `∂̄ₗ`.
  obtain ⟨C₀, hC₀, hfr⟩ := hK.exists_norm_apply_le_mul_sum_norm_apply_of_linearIndependent
    (G := ℂ) (fun l ↦ (hX l).continuous.continuousOn) hli hcard
  set n : ℝ := (Fintype.card ι : ℝ)
  refine ⟨(n * n + 1) * M * (1 + 2 * C₀), by positivity, fun φ f z hz ↦ ?_⟩
  set S := ∑ j, ‖f j z‖
  set T := ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖
  set δ : ι → ℂ := fun k ↦
    wirtingerDeriv (f k) z (X k z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X k z) * f k z
  set D := ‖∑ k, δ k‖
  have hS0 : 0 ≤ S := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hD0 : 0 ≤ D := norm_nonneg _
  have hfS (j : ι) : ‖f j z‖ ≤ S :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j z)) (Finset.mem_univ j)
  have hsumT (k : ι) : ∑ l, ‖conjWirtingerDeriv (f k) z (X l z)‖ ≤ T :=
    Finset.single_le_sum (f := fun k ↦ ∑ l, ‖conjWirtingerDeriv (f k) z (X l z)‖)
      (fun k _ ↦ by positivity) (Finset.mem_univ k)
  have hLT (j k : ι) : ‖conjWirtingerDeriv (f k) z (X j z)‖ ≤ T :=
    (Finset.single_le_sum (fun l _ ↦ norm_nonneg (conjWirtingerDeriv (f k) z (X l z)))
      (Finset.mem_univ j)).trans (hsumT k)
  have hdirT (k : ι) (v : V) (hv : ‖v‖ ≤ M) : ‖conjWirtingerDeriv (f k) z v‖ ≤ C₀ * M * T := by
    have h := hfr z hz (conjWirtingerDeriv (f k) z).toLinearMap v
    exact h.trans (by gcongr; exact hsumT k)
  -- Adding back the last term `t j k` leaves the first four terms, bounded one pair at a time.
  set t : ι → ι → ℂ := fun j k ↦
    LinearMap.trace ℂ V (wirtingerDeriv (X j) z) * f j z * conj (δ k)
  have hP (j k : ι) :
      ‖weightedPairingRemainder φ (X j) (X k) (f j) (f k) z + t j k‖ ≤
        M * S * T + 2 * (C₀ * M * S * T) + M * S * S := by
    rw [weightedPairingRemainder_def, sub_add_cancel]
    refine norm_add₄_le.trans ?_
    simp only [norm_mul, RCLike.norm_conj]
    have h1 : ‖LinearMap.trace ℂ V (wirtingerDeriv (X k) z)‖ * ‖f j z‖ *
        ‖conjWirtingerDeriv (f k) z (X j z)‖ ≤ M * S * T := by
      gcongr
      exacts [hdivM hz k, hfS j, hLT j k]
    have h2 : ‖f j z‖ * ‖conjWirtingerDeriv (f k) z (conjWirtingerDeriv (X j) z (X k z))‖ ≤
        S * (C₀ * M * T) := by
      gcongr
      exacts [hfS j, hdirT k _ (hVM hz k j)]
    have h3 : ‖conjWirtingerDeriv (f j) z (conjWirtingerDeriv (X k) z (X j z))‖ * ‖f k z‖ ≤
        C₀ * M * T * S := by
      gcongr
      exacts [hdirT j _ (hVM hz j k), hfS k]
    have h4 : ‖LinearMap.trace ℂ V
        (wirtingerDeriv (fun y ↦ conjWirtingerDeriv (X k) y (X j y)) z)‖ * ‖f j z‖ *
          ‖f k z‖ ≤ M * S * S := by
      gcongr
      exacts [hdivVM hz j k, hfS j, hfS k]
    linarith
  -- The last term, whose coefficient does not depend on `k`, sums to a product.
  have hQ : ∑ j, ∑ k, t j k =
      (∑ j, LinearMap.trace ℂ V (wirtingerDeriv (X j) z) * f j z) * conj (∑ k, δ k) := by
    rw [map_sum, Finset.sum_mul_sum]
  have hQn : ‖(∑ j, LinearMap.trace ℂ V (wirtingerDeriv (X j) z) * f j z) * conj (∑ k, δ k)‖ ≤
      M * S * D := by
    rw [norm_mul, RCLike.norm_conj, Finset.mul_sum]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    gcongr
    exact hdivM hz j
  have hsplit : ∑ j, ∑ k, weightedPairingRemainder φ (X j) (X k) (f j) (f k) z =
      ∑ j, ∑ k, (weightedPairingRemainder φ (X j) (X k) (f j) (f k) z + t j k) -
        ∑ j, ∑ k, t j k := by
    simp only [← Finset.sum_sub_distrib, add_sub_cancel_right]
  rw [hsplit, hQ]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun j _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hP j k))) hQn).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hSS := mul_nonneg hS0 hS0
  have hST := mul_nonneg hS0 hT0
  have hSD := mul_nonneg hS0 hD0
  have hMC := mul_nonneg hM hC₀.le
  have key : n * (n * (M * S * T + 2 * (C₀ * M * S * T) + M * S * S)) + M * S * D ≤
      (n * n + 1) * M * (1 + 2 * C₀) * S * (S + D + T) := by
    nlinarith [mul_nonneg (mul_nonneg hn hn) (mul_nonneg hM hSS),
      mul_nonneg (mul_nonneg hn hn) (mul_nonneg hMC hSS),
      mul_nonneg (mul_nonneg hn hn) (mul_nonneg hMC hSD),
      mul_nonneg (mul_nonneg hn hn) (mul_nonneg hM hSD),
      mul_nonneg hMC hSS, mul_nonneg hMC hST, mul_nonneg hMC hSD,
      mul_nonneg hM hSS, mul_nonneg hM hST]
  linarith

end LowerOrder

end SymplecticGeometry

end
