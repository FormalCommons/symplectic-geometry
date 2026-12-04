/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import SymplecticGeometry.Algebra.BigOperators.OffDiagonal

/-!
# Weighted integration by parts for `(0,1)`-forms

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let
`φ : V → ℝ` be a weight. Against the measure `e^{-φ} μ`, the formal adjoint of `∂̄ₑ` is `-δₑ`,
where `δₑ u = ∂ₑ u - (∂ₑ φ) u = e^{φ} ∂ₑ (e^{-φ} u)` is the Wirtinger derivative twisted by the
weight. This file proves that fact, computes the commutator of `δᵥ` with `∂̄ₑ`, and combines the
two into Hörmander's identity for compactly supported `(0,1)`-forms with one weight, the flat
computation behind the basic `L²` estimate for `∂̄`.

## Main results

* `TauCeti.integral_wirtingerDeriv_apply_mul_conj_eq_neg`: `∫ ∂ₑg * conj w = -∫ g * conj (∂̄ₑw)`
  for `C¹` functions, one of them compactly supported. It is the conjugate of the integration by
  parts `TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`, through Tau Ceti's
  `TauCeti.conjWirtingerDeriv_conj_comp_apply`.
* `TauCeti.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg`: the weighted version,
  `∫ δₑu * conj w * e^{-φ} = -∫ u * conj (∂̄ₑw) * e^{-φ}`.
* `TauCeti.wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_weighted`: the commutator
  `δᵥ (∂̄ₑ w) - ∂̄ₑ (δᵥ w) = L(e, v) w`, where `L = TauCeti.leviForm φ z` and
  `L(e, v) = ∂ᵥ ∂̄ₑ φ` (Tau Ceti's `TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm`); it
  rests on `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`.
* `TauCeti.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq`: for a basis `b` of `V` indexed by a
  finite linear order and `C²` compactly supported coefficients `fⱼ`,
  `∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ} = ∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ}`,
  with `ξ = ∑ⱼ fⱼ • b j`.
* `TauCeti.wirtingerDeriv_cexp_apply`: the chain rule `∂ᵥ (exp ∘ g) = exp (g z) * ∂ᵥ g`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.2, (4.2.8) and (4.2.9).
-/

public section

open Complex ComplexConjugate MeasureTheory

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

section Commutator

/-- The chain rule for the exponential: `∂ᵥ (exp ∘ g) = exp (g z) * ∂ᵥ g`. -/
theorem wirtingerDeriv_cexp_apply {g : V → ℂ} {z : V} (hg : DifferentiableAt ℝ g z)
    (v : V) :
    wirtingerDeriv (fun y ↦ cexp (g y)) z v = cexp (g z) * wirtingerDeriv g z v := by
  simp only [wirtingerDeriv_apply, hg.hasFDerivAt.cexp.fderiv,
    smul_apply, smul_eq_mul]
  ring

/-- **The commutator of `∂̄` with the weighted derivative.** Write
`δᵥ w = ∂ᵥ w - (∂ᵥ φ) w` for the derivative along `v` twisted by a real weight `φ`, so that
`δᵥ w = e^{φ} ∂ᵥ (e^{-φ} w)`. For `w` and `φ` of class `C²` at `z`,
`δᵥ (∂̄ₑ w) - ∂̄ₑ (δᵥ w) = (∂ᵥ ∂̄ₑ φ) w`, and the mixed second derivative `∂ᵥ ∂̄ₑ φ` is the Levi
form `leviForm φ z e v`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_weighted {w : V → ℂ}
    {φ : V → ℝ} {z : V} (hw : ContDiffAt ℝ 2 w z) (hφ : ContDiffAt ℝ 2 φ z) (e v : V) :
    (wirtingerDeriv (fun y ↦ conjWirtingerDeriv w y e) z v -
        wirtingerDeriv (fun y ↦ (φ y : ℂ)) z v * conjWirtingerDeriv w z e) -
      conjWirtingerDeriv
        (fun y ↦ wirtingerDeriv w y v - wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v * w y) z e =
      leviForm φ z e v * w z := by
  have hφc : ContDiffAt ℝ 2 (fun y ↦ (φ y : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hφ
  have hdw : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv w y v) z :=
    (hw.wirtingerDeriv_apply (m := 1) (by norm_num) v).differentiableAt one_ne_zero
  have hdφ : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v) z :=
    (hφc.wirtingerDeriv_apply (m := 1) (by norm_num) v).differentiableAt one_ne_zero
  have hw1 : DifferentiableAt ℝ w z := hw.differentiableAt (by norm_num)
  rw [conjWirtingerDeriv_fun_sub (g₂ := fun y ↦ wirtingerDeriv (fun y ↦ (φ y : ℂ)) y v * w y)
    hdw (hdφ.mul hw1), sub_apply]
  have hm := conjWirtingerDeriv_smul_apply hdφ hw1 e
  simp only [smul_eq_mul] at hm
  rw [hm, conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hφ,
    wirtingerDeriv_conjWirtingerDeriv_comm hw]
  ring

end Commutator

section IntegrationByParts

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

/-- **Integration by parts for the Wirtinger derivative against a conjugate.** For `C¹`
functions `g` and `w`, one of them compactly supported, `∫ ∂ₑg * conj w = -∫ g * conj (∂̄ₑw)`. -/
theorem integral_wirtingerDeriv_apply_mul_conj_eq_neg {g w : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hw : ContDiff ℝ 1 w) (h : HasCompactSupport g ∨ HasCompactSupport w) (e : V) :
    ∫ z, wirtingerDeriv g z e * conj (w z) ∂μ =
      -∫ z, g z * conj (conjWirtingerDeriv w z e) ∂μ := by
  have hcg : ContDiff ℝ 1 (fun y ↦ conj (g y)) := conjCLE.contDiff.comp hg
  have key : ∫ z, w z * conjWirtingerDeriv (fun y ↦ conj (g y)) z e ∂μ =
      -∫ z, conj (g z) * conjWirtingerDeriv w z e ∂μ := by
    rcases h with hgc | hwc
    · exact integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul
        (fun x _ ↦ hw.contDiffAt) hcg (hgc.comp_left (map_zero _)) e
    · rw [integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul
        (fun x _ ↦ hcg.contDiffAt) hw hwc e, neg_neg]
  calc ∫ z, wirtingerDeriv g z e * conj (w z) ∂μ
      = ∫ z, conj (w z * conjWirtingerDeriv (fun y ↦ conj (g y)) z e) ∂μ := by
        congr 1; ext z; simp [conjWirtingerDeriv_conj_comp_apply, mul_comm]
    _ = -∫ z, g z * conj (conjWirtingerDeriv w z e) ∂μ := by
        rw [integral_conj, key, map_neg, ← integral_conj]; simp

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


/-- **The weighted Kohn–Morrey–Hörmander identity.** Let `b` be a basis of `V`, indexed by a
finite linear order, `φ` a real `C²` weight, and `f = (f j)` a `(0,1)`-form with `C²`
compactly supported coefficients. Write `δⱼ u = ∂_{b j} u - (∂_{b j} φ) u` for the twisted
derivative and `∂̄ₖ = ∂̄_{b k}`. Then, against `e^{-φ} μ`,
`∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ} = ∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ}`,
where `L = leviForm φ z` and `ξ = ∑ⱼ fⱼ(z) • b j` is the vector with coordinates `fⱼ(z)`; in
coordinates `L(ξ, ξ) = ∑ⱼₖ (∂ⱼ ∂̄ₖ φ) fⱼ conj fₖ`, and it is real. -/
theorem integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℂ V) {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) {f : ι → V → ℂ}
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (hfc : ∀ j, HasCompactSupport (f j)) :
    ∫ z, (‖∑ j, (wirtingerDeriv (f j) z (b j) -
          wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (b j) * f j z)‖ ^ 2 +
        ∑ j, ∑ k with j < k,
          ‖conjWirtingerDeriv (f k) z (b j) - conjWirtingerDeriv (f j) z (b k)‖ ^ 2) *
        Real.exp (-φ z) ∂μ =
      ∫ z, ((leviForm φ z (∑ j, f j z • b j) (∑ j, f j z • b j)).re +
        ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (b k)‖ ^ 2) * Real.exp (-φ z) ∂μ := by
  set ψ : V → ℂ := fun y ↦ (φ y : ℂ)
  set E : V → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  set D : ι → V → ℂ := fun j z ↦ wirtingerDeriv (f j) z (b j) - wirtingerDeriv ψ z (b j) * f j z
   
  set A : ι → ι → V → ℂ := fun j k z ↦ conjWirtingerDeriv (f j) z (b k)
  set L : ι → ι → V → ℂ := fun j k z ↦ leviForm φ z (b j) (b k)
  -- Regularity.
  have hψ : ContDiff ℝ 2 ψ := ofRealCLM.contDiff.comp hφ
  have hdψ (v : V) : ContDiff ℝ 1 (fun z ↦ wirtingerDeriv ψ z v) :=
    contDiff_iff_contDiffAt.2 fun z ↦ hψ.contDiffAt.wirtingerDeriv_apply (by norm_num) v
  have hdf (j : ι) (v : V) : ContDiff ℝ 1 (fun z ↦ wirtingerDeriv (f j) z v) :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hf j).contDiffAt.wirtingerDeriv_apply (by norm_num) v
  have hA (j k : ι) : ContDiff ℝ 1 (A j k) :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hf j).contDiffAt.conjWirtingerDeriv_apply (by norm_num) _
  have hf1 (j : ι) : ContDiff ℝ 1 (f j) := (hf j).of_le (by norm_num)
  have hD (k : ι) : ContDiff ℝ 1 (D k) := (hdf k (b k)).sub ((hdψ (b k)).mul (hf1 k))
  have hEc : Continuous E := continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hLc (j k : ι) : Continuous (L j k) := by
    have : L j k = fun z ↦ conjWirtingerDeriv (fun y ↦ wirtingerDeriv ψ y (b k)) z (b j) :=
      funext fun z ↦ (conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hφ.contDiffAt _ _).symm
    rw [this]; exact (hdψ (b k)).continuous_conjWirtingerDeriv_apply _
  -- Everything below vanishes off the union of the supports of the `f j`.
  have hI (F : V → ℂ) (hF : Continuous F) (h0 : ∀ z, (∀ j, z ∉ tsupport (f j)) → F z = 0) :
      Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_iUnion fun j ↦ hfc j) fun z hz ↦ h0 z (by simpa using hz))
  have hv (z : V) (hz : ∀ j, z ∉ tsupport (f j)) (j : ι) (v : V) :
      f j z = 0 ∧ wirtingerDeriv (f j) z v = 0 ∧ conjWirtingerDeriv (f j) z v = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (hz j), by simp [wirtingerDeriv_of_notMem_tsupport (hz j)],
      by simp [conjWirtingerDeriv_of_notMem_tsupport (hz j)]⟩
  -- The pieces of `∫ δⱼ fⱼ conj (δₖ fₖ) e^{-φ}`.
  set X : ι → ι → V → ℂ := fun j k z ↦ conj (L j k z) * f j z * conj (f k z) * E z
  set Y : ι → ι → V → ℂ := fun j k z ↦ A j k z * conj (A k j z) * E z
  have hXi (j k : ι) : Integrable (X j k) μ :=
    hI _ (by fun_prop) fun z hz ↦ by simp [X, (hv z hz j 0).1]
  have hYi (j k : ι) : Integrable (Y j k) μ :=
    hI _ (by fun_prop) fun z hz ↦ by simp [Y, A, (hv z hz j (b k)).2.2]
  have hstep (j k : ι) :
      ∫ z, D j z * conj (D k z) * E z ∂μ = ∫ z, (X j k z + Y j k z) ∂μ := by
    have h₁ : ∫ z, D j z * conj (D k z) * E z ∂μ =
        -∫ z, f j z * conj (conjWirtingerDeriv (D k) z (b j)) * E z ∂μ :=
      integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg (hφ.of_le (by norm_num)) (hf1 j) (hD k)
        (.inl (hfc j)) (b j)
    set T : V → ℂ := fun z ↦ wirtingerDeriv (A k j) z (b k) - wirtingerDeriv ψ z (b k) * A k j z
     
    have hc (z : V) : conjWirtingerDeriv (D k) z (b j) = T z - L j k z * f k z := by
      have := wirtingerDeriv_conjWirtingerDeriv_sub_conjWirtingerDeriv_weighted
        (hf k).contDiffAt hφ.contDiffAt (b j) (b k) (z := z)
      simp only [T, A, L, D, ψ]
      linear_combination -this
    have hTc : Continuous T :=
      ((hA k j).continuous_wirtingerDeriv_apply _).sub ((hdψ _).continuous.mul (hA k j).continuous)
    have h₃ : ∫ z, T z * conj (f j z) * E z ∂μ = -∫ z, A k j z * conj (A j k z) * E z ∂μ :=
      integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg (hφ.of_le (by norm_num)) (hA k j)
        (hf1 j) (.inr (hfc j)) (b k)
    have h₄ : ∫ z, f j z * conj (T z) * E z ∂μ = -∫ z, Y j k z ∂μ := by
      have hE (z : V) : conj (E z) = E z := conj_ofReal _
      calc ∫ z, f j z * conj (T z) * E z ∂μ = ∫ z, conj (T z * conj (f j z) * E z) ∂μ := by
            congr 1; ext z; simp only [map_mul, conj_conj, hE]; ring
        _ = -∫ z, Y j k z ∂μ := by
            rw [integral_conj, h₃, map_neg, ← integral_conj]
            congr 2; ext z; simp only [Y, map_mul, conj_conj, hE]; ring
    have h₅ : (fun z ↦ f j z * conj (conjWirtingerDeriv (D k) z (b j)) * E z) =
        fun z ↦ f j z * conj (T z) * E z - X j k z := by
      ext z; simp only [hc, X, map_sub, map_mul]; ring
    have hi : Integrable (fun z ↦ f j z * conj (T z) * E z) μ :=
      hI _ (by fun_prop) fun z hz ↦ by simp [(hv z hz j 0).1]
    rw [h₁, h₅, integral_sub hi (hXi j k), h₄, integral_add (hXi j k) (hYi j k)]
    ring
  -- Summing over `j` and `k`.
  have hDi (j k : ι) : Integrable (fun z ↦ D j z * conj (D k z) * E z) μ :=
    hI _ (by fun_prop) fun z hz ↦ by simp [D, (hv z hz j (b j)).1, (hv z hz j (b j)).2.1]
  have hXY (j k : ι) : Integrable (fun z ↦ X j k z + Y j k z) μ := (hXi j k).add (hYi j k)
  have hDs (j : ι) : Integrable (fun z ↦ ∑ k, D j z * conj (D k z) * E z) μ :=
    integrable_finsetSum _ fun k _ ↦ hDi j k
  have hXYs (j : ι) : Integrable (fun z ↦ ∑ k, (X j k z + Y j k z)) μ :=
    integrable_finsetSum _ fun k _ ↦ hXY j k
  have hDss : Integrable (fun z ↦ ∑ j, ∑ k, D j z * conj (D k z) * E z) μ :=
    integrable_finsetSum _ fun j _ ↦ hDs j
  have hXYss : Integrable (fun z ↦ ∑ j, ∑ k, (X j k z + Y j k z)) μ :=
    integrable_finsetSum _ fun j _ ↦ hXYs j
  have hS : ∫ z, ∑ j, ∑ k, D j z * conj (D k z) * E z ∂μ =
      ∫ z, ∑ j, ∑ k, (X j k z + Y j k z) ∂μ := by
    rw [integral_finsetSum _ fun j _ ↦ hDs j, integral_finsetSum _ fun j _ ↦ hXYs j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hDi j k, integral_finsetSum _ fun k _ ↦ hXY j k]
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
  -- The right side, pointwise.
  have hr (z : V) : ∑ j, ∑ k, (X j k z + Y j k z) + Q z =
      ((((leviForm φ z (∑ j, f j z • b j) (∑ j, f j z • b j)).re +
        ∑ j, ∑ k, ‖A j k z‖ ^ 2) * Real.exp (-φ z) : ℝ) : ℂ) := by
    have hlevi : ((leviForm φ z (∑ j, f j z • b j) (∑ j, f j z • b j)).re : ℂ) =
        ∑ j, ∑ k, conj (L j k z) * f j z * conj (f k z) := by
      rw [leviForm_apply_self hφ.contDiffAt, ofReal_re, ← leviForm_apply_self hφ.contDiffAt]
      have hs := (isSymm_leviForm hφ.contDiffAt (x := z)).eq
      simp only [L, hs, map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hQ : Q z = (∑ j, ∑ k, ((‖A j k z‖ ^ 2 : ℝ) : ℂ) -
        ∑ j, ∑ k, A j k z * conj (A k j z)) * E z := by
      have h := Finset.sum_sum_filter_lt_add_swap
        (fun j k ↦ A j k z * conj (A j k z) - A j k z * conj (A k j z))
      simp only [sub_self, Finset.sum_const_zero, sub_zero] at h
      simp only [Q, ofReal_sum, hsq, ← Finset.sum_sub_distrib]
      rw [← h]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sub]; ring
    rw [hQ, ofReal_mul, ofReal_add, hlevi, ofReal_sum]
    simp only [X, Y, ofReal_sum, Finset.sum_add_distrib, Finset.sum_mul, sub_mul,
      add_mul]
    ring
  apply ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  calc _ = ∫ z, (∑ j, ∑ k, D j z * conj (D k z) * E z + Q z) ∂μ :=
        integral_congr_ae (.of_forall hl)
    _ = ∫ z, (∑ j, ∑ k, (X j k z + Y j k z) + Q z) ∂μ := by
        rw [integral_add hDss hQi, integral_add hXYss hQi, hS]
    _ = _ := integral_congr_ae (.of_forall hr)

end IntegrationByParts

end TauCeti

end
