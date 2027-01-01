/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.Wirtinger.WeightedIntegrationByParts
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.Basis
import SymplecticGeometry.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Normed.Group.Basic
import SymplecticGeometry.Analysis.Calculus.ContDiff.OfReal

/-!
# The weighted `L²` inequality along a frame of vector fields

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let
`X = (X j)` be vector fields, as many as `finrank ℂ V`, that are `C²` on an open set `D` and
linearly independent at each point of a compact set `K ⊆ D`. For a real `C²` weight `φ` and `C²`
functions `fⱼ` supported in `K`, the weighted identity
`SymplecticGeometry.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add`
along `X` holds up to lower-order terms. This file bounds them in `L²(e^{-φ} μ)` by `‖f‖` times
`‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + ‖(∂̄ₖ fⱼ)ⱼₖ‖`, with a constant that depends only on `X` and `K`, which
turns the identity into the inequality behind Hörmander's estimate for a varying frame.

## Main results

* `SymplecticGeometry.exists_norm_sum_sum_weightedPairingRemainder_le_sqrt_of_linearIndependent`:
  the pointwise bound
  `SymplecticGeometry.exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent` of
  the lower-order integrand, written with the pointwise `ℓ²` norms `|f| = (∑ⱼ |fⱼ|²)^{1/2}` and
  `(∑ⱼₖ |∂̄ₖ fⱼ|²)^{1/2}`.
* `SymplecticGeometry.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`:
  there is `C ≥ 0`, chosen before `φ` and `f`, with
  `∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
    + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + ‖(∂̄ₖ fⱼ)ⱼₖ‖)`.
  For fields that are `C²` on all of `V`, the identity writes the difference of the two integrals
  as `Re ∑ⱼₖ Rⱼₖ`; the pointwise bound, integrated over `K`, and the weighted Cauchy–Schwarz
  inequality `MeasureTheory.integral_mul_mul_le_sqrt_mul_sqrt` bound `|∑ⱼₖ Rⱼₖ|`. Fields that
  are only `C²` on `D` are first replaced by fields that are `C²` on `V` and agree with them near
  `K` (Tau Ceti's `ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`), which changes no
  integrand, since these only see the fields at points of `K` or vanish.
* `SymplecticGeometry.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_det_ne_zero`:
  the inequality for the frame `X j = ∑ₖ a j k • b k` of a basis `b`, with coefficients `C²`
  on `D` whose
  matrix is invertible at each point of `K`.
* `SymplecticGeometry.exists_integral_leviForm_mul_exp_le_of_linearIndependent`: for fields as
  above and complex functions `dⱼ` and `e j k m` continuous on `D`, there are `C, A ≥ 0`, chosen
  before `φ` and `f`, with
  `∫ Re L(ξ, ξ) e^{-φ} ≤ C (‖∑ⱼ δⱼ fⱼ + ∑ⱼ dⱼ fⱼ‖²
    + ∫ ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ + ∑ₘ e j k m fₘ|² e^{-φ})
    + A ‖f‖²`.
  Bounding `d` and `e` on `K` gives `‖∑ⱼ δⱼ fⱼ‖² ≤ 2 ‖∑ⱼ δⱼ fⱼ + ∑ⱼ dⱼ fⱼ‖² + c ‖f‖²`, and the
  same for the antisymmetric terms; the error terms of the previous inequality are absorbed by
  `2 x y ≤ x² + y²` (`SymplecticGeometry.le_add_add_mul_sq_of_add_sq_le`), the part with
  `∑ⱼₖ |∂̄ₖ fⱼ|²` by the same term on the left.
* `SymplecticGeometry.exists_integral_leviForm_mul_exp_le_of_det_ne_zero`: the same inequality
  for the frame `X j = ∑ₖ a j k • b k` of a basis.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Complex ComplexConjugate MeasureTheory

namespace SymplecticGeometry

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Off a set `K` containing their supports, functions `fⱼ` and their derivatives `∂fⱼ` and
`∂̄fⱼ` vanish. -/
private theorem frame_terms_eq_zero_of_notMem {ι : Type*} {f : ι → V → ℂ} {K : Set V}
    (hfK : ∀ j, tsupport (f j) ⊆ K) {z : V} (hz : z ∉ K) (j : ι) :
    f j z = 0 ∧ wirtingerDeriv (f j) z = 0 ∧ conjWirtingerDeriv (f j) z = 0 := by
  have hK' : z ∉ tsupport (f j) := fun hm ↦ hz (hfK j hm)
  exact ⟨image_eq_zero_of_notMem_tsupport hK', wirtingerDeriv_of_notMem_tsupport hK',
    conjWirtingerDeriv_of_notMem_tsupport hK'⟩

/-- The integrands of the weighted inequality see the fields only at points of `K`: if
`Y j = X j` on `K` and the `f j` are supported in `K`, the vector `ξ`, the terms `δⱼ fⱼ` and
the derivatives `∂̄ₖ fⱼ` are the same along `X` and along `Y`. -/
private theorem frame_terms_eq_of_eqOn {ι : Type*} [Fintype ι] {X Y : ι → V → V} {K : Set V}
    (hYX : ∀ {z}, z ∈ K → ∀ j, Y j z = X j z) (φ : V → ℝ) {f : ι → V → ℂ}
    (hfK : ∀ j, tsupport (f j) ⊆ K) (z : V) :
    ∑ j, f j z • Y j z = ∑ j, f j z • X j z ∧
      (∀ j, wirtingerDeriv (f j) z (Y j z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Y j z) * f j z =
        wirtingerDeriv (f j) z (X j z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z) ∧
      ∀ j k, conjWirtingerDeriv (f j) z (Y k z) = conjWirtingerDeriv (f j) z (X k z) := by
  by_cases hz : z ∈ K
  · simp only [hYX hz, implies_true, and_self]
  have h0 := frame_terms_eq_zero_of_notMem hfK hz
  simp [fun j ↦ (h0 j).1, fun j ↦ (h0 j).2.1, fun j ↦ (h0 j).2.2]

/-- The frame `X j = ∑ₖ a j k • b k` of a basis `b`, with coefficients `C²` on `D`, is `C²`
on `D`. -/
private theorem contDiffOn_frame {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    {a : ι → ι → V → ℂ} {X : ι → V → V} {D : Set V} (ha : ∀ j k, ContDiffOn ℝ 2 (a j k) D)
    (hXa : ∀ j, ∀ z ∈ D, X j z = ∑ k, a j k z • b k) (j : ι) : ContDiffOn ℝ 2 (X j) D :=
  (ContDiffOn.sum fun k _ ↦ (ha j k).smul contDiffOn_const).congr fun z hz ↦ hXa j z hz

/-- For `C²` fields `X j`, a `C²` weight `φ` and `C²` functions `fⱼ`, the terms
`δⱼ fⱼ = ∂_{X j} fⱼ - (∂_{X j} φ) fⱼ` and `∂̄ₖ fⱼ = ∂̄fⱼ(·) (X k ·)` are continuous. -/
private theorem continuous_frame_terms {ι : Type*} {X : ι → V → V}
    (hX : ∀ j, ContDiff ℝ 2 (X j)) {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) {f : ι → V → ℂ}
    (hf : ∀ j, ContDiff ℝ 2 (f j)) :
    (∀ j, Continuous fun z ↦
        wirtingerDeriv (f j) z (X j z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z) ∧
      ∀ j k, Continuous fun z ↦ conjWirtingerDeriv (f j) z (X k z) := by
  have hX1 (j : ι) : ContDiff ℝ 1 (X j) := (hX j).of_le (by norm_num)
  have hf1 (j : ι) : ContDiff ℝ 1 (f j) := (hf j).of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  refine ⟨fun j ↦ ?_, fun j k ↦ ?_⟩
  · exact ((hf1 j).continuous_wirtingerDeriv_apply_of_continuous (hX1 j).continuous).sub
      ((hφ1.ofReal.continuous_wirtingerDeriv_apply_of_continuous
        (hX1 j).continuous).mul (hf j).continuous)
  · exact (hf1 j).continuous_conjWirtingerDeriv_apply_of_continuous (hX1 k).continuous

section Pointwise

variable [FiniteDimensional ℂ V]

/-- **The pointwise bound for the lower-order terms, in `ℓ²` form.** In the setting of
`SymplecticGeometry.exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent`, with
`rⱼₖ = SymplecticGeometry.weightedPairingRemainder φ (X j) (X k) (f j) (f k)`, there is `C ≥ 0`,
depending only on `X` and `K`, such that for every weight `φ`, all functions `fⱼ` and every
`z ∈ K`, `‖∑ⱼₖ rⱼₖ(z)‖ ≤ C |f(z)| (|f(z)| + ‖∑ⱼ δⱼ fⱼ z‖ + (∑ⱼₖ ‖∂̄ₖ fⱼ z‖²)^{1/2})`,
where `|f(z)| = (∑ⱼ ‖fⱼ z‖²)^{1/2}`. -/
theorem exists_norm_sum_sum_weightedPairingRemainder_le_sqrt_of_linearIndependent {ι : Type*}
    [Fintype ι] {X : ι → V → V} (hX : ∀ j, ContDiff ℝ 2 (X j)) {K : Set V} (hK : IsCompact K)
    (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
    (hcard : Fintype.card ι = Module.finrank ℂ V) :
    ∃ C ≥ 0, ∀ (φ : V → ℝ) (f : ι → V → ℂ), ∀ z ∈ K,
      ‖∑ j, ∑ k, weightedPairingRemainder φ (X j) (X k) (f j) (f k) z‖ ≤
        C * √(∑ j, ‖f j z‖ ^ 2) * (√(∑ j, ‖f j z‖ ^ 2) +
          ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
            wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ +
          √(∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2)) := by
  obtain ⟨C, hC, hpt⟩ :=
    exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent hX hK hli hcard
  set n : ℝ := (Fintype.card ι : ℝ)
  refine ⟨C * (n + 1) ^ 3, by positivity, fun φ f z hz ↦ (hpt φ f z hz).trans ?_⟩
  set D := ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
    wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖
  set A : ι → ι → ℂ := fun j k ↦ conjWirtingerDeriv (f j) z (X k z)
  set q := √(∑ j, ‖f j z‖ ^ 2)
  set t := √(∑ j, ∑ k, ‖A j k‖ ^ 2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  have hfq (j : ι) : ‖f j z‖ ≤ q :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (Finset.single_le_sum
      (f := fun j ↦ ‖f j z‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  have hAt (j k : ι) : ‖A j k‖ ≤ t :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((Finset.single_le_sum (f := fun k ↦ ‖A j k‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ k)).trans (Finset.single_le_sum
          (f := fun j ↦ ∑ k, ‖A j k‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)))
  have hS : ∑ j, ‖f j z‖ ≤ n * q := by
    simpa [n] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hfq j
  have hT : ∑ j, ∑ k, ‖A j k‖ ≤ n * (n * t) := by
    simpa [n] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hAt j k
  have h1 : (∑ j, ‖f j z‖) * (∑ j, ‖f j z‖ + D + ∑ j, ∑ k, ‖A j k‖) ≤
      n * q * (n * q + D + n * (n * t)) := by
    gcongr
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn1 : n ^ 2 ≤ (n + 1) ^ 3 := by nlinarith
  have hn2 : n ≤ (n + 1) ^ 3 := by nlinarith
  have hn3 : n ^ 3 ≤ (n + 1) ^ 3 := by gcongr; linarith
  have h2 : n * q * (n * q + D + n * (n * t)) ≤ (n + 1) ^ 3 * (q * (q + D + t)) := by
    nlinarith [mul_le_mul_of_nonneg_right hn1 (mul_nonneg hq0 hq0),
      mul_le_mul_of_nonneg_right hn2 (mul_nonneg hq0 hD0),
      mul_le_mul_of_nonneg_right hn3 (mul_nonneg hq0 ht0)]
  calc C * (∑ j, ‖f j z‖) * (∑ j, ‖f j z‖ + D + ∑ j, ∑ k, ‖A j k‖)
      = C * ((∑ j, ‖f j z‖) * (∑ j, ‖f j z‖ + D + ∑ j, ∑ k, ‖A j k‖)) := by ring
    _ ≤ C * ((n + 1) ^ 3 * (q * (q + D + t))) := mul_le_mul_of_nonneg_left (h1.trans h2) hC
    _ = _ := by ring

end Pointwise

section Estimate

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

/-- The case of
`SymplecticGeometry.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`
in which the vector fields `X j` are `C²` on all of `V`. -/
private theorem exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_contDiff {ι : Type*}
    [Fintype ι] [LinearOrder ι] {X : ι → V → V} (hX : ∀ j, ContDiff ℝ 2 (X j)) {K : Set V}
    (hK : IsCompact K) (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
    (hcard : Fintype.card ι = Module.finrank ℂ V) :
    ∃ C ≥ 0, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ f : ι → V → ℂ, (∀ j, ContDiff ℝ 2 (f j)) →
      (∀ j, tsupport (f j) ⊆ K) →
      ∫ z, ((leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re +
          ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        ∫ z, (‖∑ j, (wirtingerDeriv (f j) z (X j z) -
            wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 +
          ∑ j, ∑ k with j < k,
            ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
          Real.exp (-φ z) ∂μ +
        C * √(∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ) *
          (√(∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ) +
            √(∫ z, ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
              wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 *
                Real.exp (-φ z) ∂μ) +
            √(∫ z, (∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
              Real.exp (-φ z) ∂μ)) := by
  obtain ⟨C, hC, hpt⟩ :=
    exists_norm_sum_sum_weightedPairingRemainder_le_sqrt_of_linearIndependent hX hK hli hcard
  refine ⟨C, hC, fun φ hφ f hf hfK ↦ ?_⟩
  have hfc (j : ι) : HasCompactSupport (f j) := hK.of_isClosed_subset (isClosed_tsupport _) (hfK j)
  set e : V → ℝ := fun z ↦ Real.exp (-φ z)
  set A : ι → ι → V → ℂ := fun j k z ↦ conjWirtingerDeriv (f j) z (X k z)
  set δ : ι → V → ℂ := fun k z ↦
    wirtingerDeriv (f k) z (X k z) - wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X k z) * f k z
  set r : ι → ι → V → ℂ := fun j k ↦ weightedPairingRemainder φ (X j) (X k) (f j) (f k)
  have hid := integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add (μ := μ) hX hφ hf hfc
  -- Regularity, and vanishing off `K`.
  obtain ⟨hδ, hA⟩ := continuous_frame_terms hX hφ hf
  have h0 {z : V} (hz : z ∉ K) := frame_terms_eq_zero_of_notMem hfK hz
  have hfc' (j : ι) : Continuous (f j) := (hf j).continuous
  have hr (j k : ι) : Continuous (r j k) :=
    continuous_weightedPairingRemainder (hφ.of_le (by norm_num)) ((hX j).of_le (by norm_num))
      (hX k) ((hf j).of_le (by norm_num)) ((hf k).of_le (by norm_num))
  have he : Continuous e := Real.continuous_exp.comp hφ.continuous.neg
  have he0 (z : V) : 0 ≤ e z := (Real.exp_pos _).le
  have hf0 {z : V} (hz : z ∉ K) (j : ι) : f j z = 0 := (h0 hz j).1
  have hr0 {z : V} (hz : z ∉ K) (j k : ι) : r j k z = 0 :=
    weightedPairingRemainder_eq_zero (hf0 hz j) (hf0 hz k)
  have hw0 {z : V} (hz : z ∉ K) (j : ι) : wirtingerDeriv (f j) z = 0 := (h0 hz j).2.1
  have hc0 {z : V} (hz : z ∉ K) (j : ι) : conjWirtingerDeriv (f j) z = 0 := (h0 hz j).2.2
  have hI {F : V → ℝ} (hF : Continuous F) (h0 : ∀ z ∉ K, F z = 0) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  -- The pointwise quantities `|f|`, `|∑ⱼ δⱼ fⱼ|` and `(∑ⱼₖ |∂̄ₖ fⱼ|²)^{1/2}`.
  set q : V → ℝ := fun z ↦ √(∑ j, ‖f j z‖ ^ 2)
  set D : V → ℝ := fun z ↦ ‖∑ j, δ j z‖
  set t : V → ℝ := fun z ↦ √(∑ j, ∑ k, ‖A j k z‖ ^ 2)
  have hq : Continuous q := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ ↦ (hfc' j).norm.pow 2)
  have hD : Continuous D := (continuous_finsetSum _ fun j _ ↦ hδ j).norm
  have ht : Continuous t := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦ (hA j k).norm.pow 2)
  have hq0 (z : V) (hz : z ∉ K) : q z = 0 := by simp [q, hf0 hz]
  have hD0 (z : V) (hz : z ∉ K) : D z = 0 := by simp [D, δ, hf0 hz, hw0 hz]
  have ht0 (z : V) (hz : z ∉ K) : t z = 0 := by simp [t, A, hc0 hz]
  -- Cauchy–Schwarz in `L²(e^{-φ} μ)`, for functions that are continuous and vanish off `K`.
  have hCS {g h : V → ℝ} (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ z ∉ K, g z = 0)
      (hh0 : ∀ z ∉ K, h z = 0) :
      ∫ z, g z * h z * e z ∂μ ≤ √(∫ z, g z ^ 2 * e z ∂μ) * √(∫ z, h z ^ 2 * e z ∂μ) := by
    have hm {g : V → ℝ} (hg : Continuous g) (hg0 : ∀ z ∉ K, g z = 0) :
        MemLp (fun z ↦ g z * √(e z)) 2 μ :=
      (hg.mul (Real.continuous_sqrt.comp he)).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hK fun z hz ↦ by simp [hg0 z hz])
    exact integral_mul_mul_le_sqrt_mul_sqrt (.of_forall he0) (hm hg hg0) (hm hh hh0)
  -- The lower-order terms, as one integral.
  have hri (j k : ι) : Integrable (fun z ↦ r j k z * (e z : ℂ)) μ :=
    ((hr j k).mul (continuous_ofReal.comp he)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by simp [hr0 hz])
  have hR : ∑ j, ∑ k, ∫ z, r j k z * (e z : ℂ) ∂μ =
      ∫ z, (∑ j, ∑ k, r j k z) * (e z : ℂ) ∂μ := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hri j k]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hri j k).symm
  -- The pointwise bound, multiplied by the weight.
  set B : V → ℝ := fun z ↦ C * (q z * q z * e z + q z * D z * e z + q z * t z * e z)
  have hpt' (z : V) : ‖(∑ j, ∑ k, r j k z) * (e z : ℂ)‖ ≤ B z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 z)]
    have hB : B z = C * q z * (q z + D z + t z) * e z := by simp only [B]; ring
    rw [hB]
    gcongr
    by_cases hz : z ∈ K
    · exact hpt φ f z hz
    · have h0 : ∑ j, ∑ k, r j k z = 0 := by simp [hr0 hz]
      simp [h0, hq0 z hz]
  -- Integrating, and Cauchy–Schwarz for each product.
  have hqq : Integrable (fun z ↦ q z * q z * e z) μ :=
    hI ((hq.mul hq).mul he) fun z hz ↦ by simp [hq0 z hz]
  have hqD : Integrable (fun z ↦ q z * D z * e z) μ :=
    hI ((hq.mul hD).mul he) fun z hz ↦ by simp [hq0 z hz]
  have hqt : Integrable (fun z ↦ q z * t z * e z) μ :=
    hI ((hq.mul ht).mul he) fun z hz ↦ by simp [hq0 z hz]
  have hBi : ∫ z, B z ∂μ = C * (∫ z, q z * q z * e z ∂μ + ∫ z, q z * D z * e z ∂μ +
      ∫ z, q z * t z * e z ∂μ) := by
    simp only [B]
    rw [integral_const_mul, integral_add (f := fun z ↦ q z * q z * e z + q z * D z * e z)
      (hqq.add hqD) hqt, integral_add hqq hqD]
  have hq2 : ∫ z, q z ^ 2 * e z ∂μ = ∫ z, (∑ j, ‖f j z‖ ^ 2) * e z ∂μ :=
    integral_congr_ae (.of_forall fun z ↦ by
      simp only [q]; rw [Real.sq_sqrt (by positivity)])
  have ht2 : ∫ z, t z ^ 2 * e z ∂μ = ∫ z, (∑ j, ∑ k, ‖A j k z‖ ^ 2) * e z ∂μ :=
    integral_congr_ae (.of_forall fun z ↦ by
      simp only [t]; rw [Real.sq_sqrt (by positivity)])
  have h1 := hCS hq hq hq0 hq0
  have h2 := hCS hq hD hq0 hD0
  have h3 := hCS hq ht hq0 ht0
  rw [hq2] at h1 h2 h3
  rw [ht2] at h3
  have hnorm : ‖∑ j, ∑ k, ∫ z, r j k z * (e z : ℂ) ∂μ‖ ≤ ∫ z, B z ∂μ := by
    have hBint : Integrable B μ := ((hqq.add hqD).add hqt).const_mul C
    rw [hR]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun z ↦ norm_nonneg _) hBint (.of_forall hpt'))
  have hre := (neg_le_abs (∑ j, ∑ k, ∫ z, r j k z * (e z : ℂ) ∂μ).re).trans
    (Complex.abs_re_le_norm _)
  have hfin : -(∑ j, ∑ k, ∫ z, r j k z * (e z : ℂ) ∂μ).re ≤
      C * √(∫ z, (∑ j, ‖f j z‖ ^ 2) * e z ∂μ) * (√(∫ z, (∑ j, ‖f j z‖ ^ 2) * e z ∂μ) +
        √(∫ z, D z ^ 2 * e z ∂μ) + √(∫ z, (∑ j, ∑ k, ‖A j k z‖ ^ 2) * e z ∂μ)) := by
    refine hre.trans (hnorm.trans ?_)
    rw [hBi]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hC).trans_eq ?_
    ring
  rw [hid, add_assoc]
  exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp hfin)

/-- **The weighted inequality along a frame of vector fields, with lower-order errors.** Let
`X = (X j)` be a family of vector fields on `V`, indexed by a finite linear order with as many
elements as `finrank ℂ V`, that are `C²` on an open set `D`, and let `K ⊆ D` be a compact set at
each point of which the vectors `X j z` are linearly independent. Write
`δⱼ u = ∂_{X j} u - (∂_{X j} φ) u` and `∂̄ₖ u = ∂̄u(·) (X k ·)`, and let `‖g‖` be the norm of
`L²(e^{-φ} μ)`. Then there is `C ≥ 0`, chosen before the weight and the functions, such that for
every real `C²` weight `φ` and all `C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`,
`∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
  + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + (∫ ∑ⱼₖ |∂̄ₖ fⱼ|² e^{-φ})^{1/2})`,
where `L = leviForm φ z`, `ξ = ∑ⱼ fⱼ(z) • X j z` and `‖f‖² = ∫ ∑ⱼ |fⱼ|² e^{-φ}`. -/
theorem exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent {ι : Type*}
    [Fintype ι] [LinearOrder ι] {X : ι → V → V} {D : Set V} (hD : IsOpen D)
    (hX : ∀ j, ContDiffOn ℝ 2 (X j) D) {K : Set V} (hK : IsCompact K) (hKD : K ⊆ D)
    (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
    (hcard : Fintype.card ι = Module.finrank ℂ V) :
    ∃ C ≥ 0, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ f : ι → V → ℂ, (∀ j, ContDiff ℝ 2 (f j)) →
      (∀ j, tsupport (f j) ⊆ K) →
      ∫ z, ((leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re +
          ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        ∫ z, (‖∑ j, (wirtingerDeriv (f j) z (X j z) -
            wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 +
          ∑ j, ∑ k with j < k,
            ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
          Real.exp (-φ z) ∂μ +
        C * √(∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ) *
          (√(∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ) +
            √(∫ z, ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
              wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 *
                Real.exp (-φ z) ∂μ) +
            √(∫ z, (∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
              Real.exp (-φ z) ∂μ)) := by
  choose Y hY _ _ _ hYK using fun j ↦ (hX j).exists_contDiff_eventuallyEq_on_isCompact hK hD hKD
  have hYK {z : V} (hz : z ∈ K) (j : ι) : Y j z = X j z := (hYK j z hz).eq_of_nhds
  obtain ⟨C, hC, h⟩ :=
    exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_contDiff (μ := μ) hY hK
      (fun z hz ↦ by simpa [hYK hz] using hli z hz) hcard
  refine ⟨C, hC, fun φ hφ f hf hfK ↦ ?_⟩
  have hξ (z : V) := (frame_terms_eq_of_eqOn hYK φ hfK z).1
  have hδ (z : V) := (frame_terms_eq_of_eqOn hYK φ hfK z).2.1
  have hc (z : V) := (frame_terms_eq_of_eqOn hYK φ hfK z).2.2
  simpa only [hξ, hδ, hc] using h φ hφ f hf hfK

/-- **The weighted inequality for a frame given by its coefficients.** Let `b` be a basis of `V`
indexed by a finite linear order, `D ⊆ V` open, and `a j k` complex functions that are `C²` on
`D`, and let the vector fields `X j` satisfy `X j z = ∑ₖ a j k z • b k` for `z ∈ D`. If
`K ⊆ D` is compact and the matrix `(a j k z)ⱼₖ` is invertible at each point of `K`, then there
is `C ≥ 0`, chosen before the weight and the functions, such that
`∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
  + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + (∫ ∑ⱼₖ |∂̄ₖ fⱼ|² e^{-φ})^{1/2})`
for every real `C²` weight `φ` and all `C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`, in the
notation of
`SymplecticGeometry.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`. -/
theorem exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_det_ne_zero {ι : Type*}
    [Fintype ι] [LinearOrder ι] (b : Module.Basis ι ℂ V) {a : ι → ι → V → ℂ} {X : ι → V → V}
    {D : Set V} (hD : IsOpen D) (ha : ∀ j k, ContDiffOn ℝ 2 (a j k) D)
    (hXa : ∀ j, ∀ z ∈ D, X j z = ∑ k, a j k z • b k) {K : Set V} (hK : IsCompact K)
    (hKD : K ⊆ D) (hdet : ∀ z ∈ K, (Matrix.of fun j k ↦ a j k z).det ≠ 0) :
    ∃ C ≥ 0, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ f : ι → V → ℂ, (∀ j, ContDiff ℝ 2 (f j)) →
      (∀ j, tsupport (f j) ⊆ K) →
      ∫ z, ((leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re +
          ∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        ∫ z, (‖∑ j, (wirtingerDeriv (f j) z (X j z) -
            wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 +
          ∑ j, ∑ k with j < k,
            ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
          Real.exp (-φ z) ∂μ +
        C * √(∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ) *
          (√(∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ) +
            √(∫ z, ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
              wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)‖ ^ 2 *
                Real.exp (-φ z) ∂μ) +
            √(∫ z, (∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
              Real.exp (-φ z) ∂μ)) := by
  exact exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent hD
    (contDiffOn_frame b ha hXa) hK hKD
    (fun z hz ↦ b.linearIndependent_of_det_ne_zero (fun j ↦ hXa j z (hKD hz)) (hdet z hz))
    (Module.finrank_eq_card_basis b).symm

end Estimate

/-- **Absorbing the error terms.** If `I + t² ≤ p² + Q + c x (x + p + t)`, then
`I ≤ (3/2) p² + Q + (c + c²) x²`: the products `c x p` and `c x t` are bounded by
`p² / 2 + c² x² / 2` and `t² + c² x² / 4`. -/
theorem le_add_add_mul_sq_of_add_sq_le {I Q c x p t : ℝ}
    (h : I + t ^ 2 ≤ p ^ 2 + Q + c * x * (x + p + t)) :
    I ≤ 3 / 2 * p ^ 2 + Q + (c + c ^ 2) * x ^ 2 := by
  nlinarith [sq_nonneg (p - c * x), sq_nonneg (t - c * x / 2)]

section Perturbed

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

/-- The case of
`SymplecticGeometry.exists_integral_leviForm_mul_exp_le_of_linearIndependent` in which the
vector fields `X j` are `C²` on all of `V`. -/
private theorem exists_integral_leviForm_mul_exp_le_of_contDiff {ι : Type*}
    [Fintype ι] [LinearOrder ι] {X : ι → V → V} (hX : ∀ j, ContDiff ℝ 2 (X j)) {D : Set V}
    (hD : IsOpen D) {K : Set V} (hK : IsCompact K) (hKD : K ⊆ D)
    (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
    (hcard : Fintype.card ι = Module.finrank ℂ V) {d : ι → V → ℂ}
    (hd : ∀ j, ContinuousOn (d j) D) {e : ι → ι → ι → V → ℂ}
    (he : ∀ j k m, ContinuousOn (e j k m) D) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ f : ι → V → ℂ,
      (∀ j, ContDiff ℝ 2 (f j)) → (∀ j, tsupport (f j) ⊆ K) →
      ∫ z, (leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re * Real.exp (-φ z) ∂μ ≤
        C * (∫ z, ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
              wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z) + ∑ j, d j z * f j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ +
          ∫ z, (∑ j, ∑ k with j < k, ‖conjWirtingerDeriv (f k) z (X j z) -
              conjWirtingerDeriv (f j) z (X k z) + ∑ m, e j k m z * f m z‖ ^ 2) *
            Real.exp (-φ z) ∂μ) +
        A * ∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ := by
  obtain ⟨C, hC, h⟩ :=
    exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_contDiff (μ := μ) hX hK hli hcard
  -- One bound `B` for all the coefficients `d j` and `e j k m` on `K`.
  obtain ⟨cd, hcd⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_pi.2 hd).mono hKD : ContinuousOn (fun z j ↦ d j z) K)
  obtain ⟨ce, hce⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_pi.2 fun j ↦ continuousOn_pi.2 fun k ↦ continuousOn_pi.2 (he j k)).mono hKD :
      ContinuousOn (fun z j k m ↦ e j k m z) K)
  set B : ℝ := max cd ce
  have hdB (j : ι) {z : V} (hz : z ∈ K) : ‖d j z‖ ≤ B :=
    ((norm_le_pi_norm (fun j ↦ d j z) j).trans (hcd z hz)).trans (le_max_left _ _)
  have heB (j k m : ι) {z : V} (hz : z ∈ K) : ‖e j k m z‖ ≤ B :=
    (((norm_le_pi_norm (fun m ↦ e j k m z) m).trans <|
      (norm_le_pi_norm (fun k m ↦ e j k m z) k).trans <|
        norm_le_pi_norm (fun j k m ↦ e j k m z) j).trans (hce z hz)).trans (le_max_right _ _)
  set n : ℝ := (Fintype.card ι : ℝ)
  refine ⟨3, by norm_num, 3 * (B ^ 2 * n) + 2 * (B ^ 2 * n ^ 3) + (C + C ^ 2), by positivity,
    fun φ hφ f hf hfK ↦ ?_⟩
  set w : V → ℝ := fun z ↦ Real.exp (-φ z)
  have hw : Continuous w := Real.continuous_exp.comp hφ.continuous.neg
  have hw0 (z : V) : 0 ≤ w z := (Real.exp_pos _).le
  set δ : V → ℂ := fun z ↦ ∑ j, (wirtingerDeriv (f j) z (X j z) -
    wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z)
  set A : ι → ι → V → ℂ := fun j k z ↦ conjWirtingerDeriv (f j) z (X k z)
  set Δd : V → ℂ := fun z ↦ ∑ j, d j z * f j z
  set Δe : ι → ι → V → ℂ := fun j k z ↦ ∑ m, e j k m z * f m z
  set N : V → ℝ := fun z ↦ ∑ j, ‖f j z‖ ^ 2
  -- Regularity, and vanishing off `K`.
  obtain ⟨hδj, hA⟩ := continuous_frame_terms hX hφ hf
  have h0 {z : V} (hz : z ∉ K) := frame_terms_eq_zero_of_notMem hfK hz
  have hfc (j : ι) : Continuous (f j) := (hf j).continuous
  have hf0 {z : V} (hz : z ∉ K) (j : ι) : f j z = 0 := (h0 hz j).1
  have hwd0 {z : V} (hz : z ∉ K) (j : ι) : wirtingerDeriv (f j) z = 0 := (h0 hz j).2.1
  have hc0 {z : V} (hz : z ∉ K) (j : ι) : conjWirtingerDeriv (f j) z = 0 := (h0 hz j).2.2
  have hI {F : V → ℝ} (hF : Continuous F) (h0 : ∀ z ∉ K, F z = 0) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have hδ : Continuous δ := continuous_finsetSum _ fun k _ ↦ hδj k
  have hdf (m : ι) {c : V → ℂ} (hc : ContinuousOn c D) : Continuous fun z ↦ c z * f m z :=
    (hc.mul (hfc m).continuousOn).continuous_of_tsupport_subset hD
      (tsupport_mul_subset_right.trans ((hfK m).trans hKD))
  have hΔd : Continuous Δd := continuous_finsetSum _ fun j _ ↦ hdf j (hd j)
  have hΔe (j k : ι) : Continuous (Δe j k) :=
    continuous_finsetSum _ fun m _ ↦ hdf m (he j k m)
  have hN : Continuous N := continuous_finsetSum _ fun j _ ↦ (hfc j).norm.pow 2
  have hξ : Continuous fun z ↦ ∑ j, f j z • X j z :=
    continuous_finsetSum _ fun j _ ↦ (hfc j).smul (hX j).continuous
  -- The integrands.
  have iL : Integrable (fun z ↦
      (leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re * w z) μ :=
    hI ((Complex.continuous_re.comp (hφ.continuous_leviForm_apply_of_continuous hξ hξ)).mul hw)
      fun z hz ↦ by simp [hf0 hz]
  have iT : Integrable (fun z ↦ (∑ j, ∑ k, ‖A j k z‖ ^ 2) * w z) μ :=
    hI ((continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      (hA j k).norm.pow 2).mul hw) fun z hz ↦ by simp [A, hc0 hz]
  have iP : Integrable (fun z ↦ ‖δ z‖ ^ 2 * w z) μ :=
    hI ((hδ.norm.pow 2).mul hw) fun z hz ↦ by simp [δ, hf0 hz, hwd0 hz]
  have iQ : Integrable (fun z ↦ (∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2) * w z) μ :=
    hI ((continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      ((hA k j).sub (hA j k)).norm.pow 2).mul hw) fun z hz ↦ by simp [A, hc0 hz]
  have iP' : Integrable (fun z ↦ ‖δ z + Δd z‖ ^ 2 * w z) μ :=
    hI (((hδ.add hΔd).norm.pow 2).mul hw) fun z hz ↦ by simp [δ, Δd, hf0 hz, hwd0 hz]
  have iQ' : Integrable
      (fun z ↦ (∑ j, ∑ k with j < k, ‖A k j z - A j k z + Δe j k z‖ ^ 2) * w z) μ :=
    hI ((continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      (((hA k j).sub (hA j k)).add (hΔe j k)).norm.pow 2).mul hw)
      fun z hz ↦ by simp [A, Δe, hc0 hz, hf0 hz]
  have iN : Integrable (fun z ↦ N z * w z) μ :=
    hI (hN.mul hw) fun z hz ↦ by simp [N, hf0 hz]
  -- The pointwise bounds for the perturbations.
  have hpert {c : ι → V → ℂ} (hc : ∀ j, ∀ z ∈ K, ‖c j z‖ ≤ B) (z : V) :
      ‖∑ j, c j z * f j z‖ ^ 2 ≤ B ^ 2 * n * N z := by
    by_cases hz : z ∈ K
    swap
    · simp [N, hf0 hz]
    have hc2 : ∑ j, ‖c j z‖ ^ 2 ≤ B ^ 2 * n := by
      simpa [n, mul_comm] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        pow_le_pow_left₀ (norm_nonneg _) (hc j z hz) 2
    calc ‖∑ j, c j z * f j z‖ ^ 2 ≤ (∑ j, ‖c j z‖ * ‖f j z‖) ^ 2 := by
          gcongr; exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ (∑ j, ‖c j z‖ ^ 2) * N z := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ B ^ 2 * n * N z := by gcongr
  have hsq (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖a + b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    simpa [mul_add] using TauCeti.norm_sub_sq_le_two_mul a 0 (-b)
  have hPt (z : V) : ‖δ z‖ ^ 2 * w z ≤
      2 * (‖δ z + Δd z‖ ^ 2 * w z) + 2 * (B ^ 2 * n) * (N z * w z) := by
    have h1 : ‖δ z‖ ^ 2 ≤ 2 * ‖δ z + Δd z‖ ^ 2 + 2 * (B ^ 2 * n * N z) := by
      have h2 : ‖Δd z‖ ^ 2 ≤ B ^ 2 * n * N z := hpert hdB z
      linarith [hsq (δ z) (Δd z)]
    calc ‖δ z‖ ^ 2 * w z ≤ (2 * ‖δ z + Δd z‖ ^ 2 + 2 * (B ^ 2 * n * N z)) * w z :=
          mul_le_mul_of_nonneg_right h1 (hw0 z)
      _ = _ := by ring
  have hQt (z : V) : (∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2) * w z ≤
      2 * ((∑ j, ∑ k with j < k, ‖A k j z - A j k z + Δe j k z‖ ^ 2) * w z) +
        2 * (B ^ 2 * n ^ 3) * (N z * w z) := by
    have hpairs : ∑ j : ι, ∑ k with j < k, B ^ 2 * n * N z ≤ n ^ 2 * (B ^ 2 * n * N z) := by
      have h0 : 0 ≤ B ^ 2 * n * N z := by positivity
      calc ∑ j : ι, ∑ k with j < k, B ^ 2 * n * N z
          ≤ ∑ _j : ι, ∑ _k : ι, B ^ 2 * n * N z := Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ h0
        _ = _ := by simp [n]; ring
    have h1 : ∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2 ≤
        ∑ j, ∑ k with j < k, (2 * ‖A k j z - A j k z + Δe j k z‖ ^ 2 +
          2 * (B ^ 2 * n * N z)) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        (hsq _ (Δe j k z)).trans (by gcongr; exact hpert (heB j k) z)
    have h2 : ∑ j, ∑ k with j < k, (2 * ‖A k j z - A j k z + Δe j k z‖ ^ 2 +
          2 * (B ^ 2 * n * N z)) = 2 * ∑ j, ∑ k with j < k, ‖A k j z - A j k z + Δe j k z‖ ^ 2 +
        2 * ∑ j : ι, ∑ k with j < k, B ^ 2 * n * N z := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    calc (∑ j, ∑ k with j < k, ‖A k j z - A j k z‖ ^ 2) * w z
        ≤ (2 * ∑ j, ∑ k with j < k, ‖A k j z - A j k z + Δe j k z‖ ^ 2 +
            2 * (n ^ 2 * (B ^ 2 * n * N z))) * w z :=
          mul_le_mul_of_nonneg_right (by linarith) (hw0 z)
      _ = _ := by ring
  -- Integrating the pointwise bounds, both of the form `F ≤ 2 G + c N w`.
  have hint {F G : V → ℝ} (c : ℝ) (hF : Integrable F μ) (hG : Integrable G μ)
      (hFG : ∀ z, F z ≤ 2 * G z + c * (N z * w z)) :
      ∫ z, F z ∂μ ≤ 2 * ∫ z, G z ∂μ + c * ∫ z, N z * w z ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hG.const_mul _) (iN.const_mul _)]
    exact integral_mono hF ((hG.const_mul _).add (iN.const_mul _)) hFG
  have hP := hint _ iP iP' hPt
  have hQ := hint _ iQ iQ' hQt
  -- The inequality with lower-order errors, and the absorption.
  have h0 := h φ hφ f hf hfK
  simp only [add_mul] at h0
  rw [integral_add iL iT, integral_add iP iQ] at h0
  have hN0 : 0 ≤ ∫ z, N z * w z ∂μ := integral_nonneg fun z ↦ mul_nonneg (by positivity) (hw0 z)
  have hP0 : 0 ≤ ∫ z, ‖δ z‖ ^ 2 * w z ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg (by positivity) (hw0 z)
  have hT0 : 0 ≤ ∫ z, (∑ j, ∑ k, ‖A j k z‖ ^ 2) * w z ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg (by positivity) (hw0 z)
  have habs := le_add_add_mul_sq_of_add_sq_le (x := √(∫ z, N z * w z ∂μ))
    (p := √(∫ z, ‖δ z‖ ^ 2 * w z ∂μ)) (t := √(∫ z, (∑ j, ∑ k, ‖A j k z‖ ^ 2) * w z ∂μ))
    (by rw [Real.sq_sqrt hP0, Real.sq_sqrt hT0]; exact h0)
  rw [Real.sq_sqrt hP0, Real.sq_sqrt hN0] at habs
  have hPQ0 : 0 ≤ ∫ z, (∑ j, ∑ k with j < k, ‖A k j z - A j k z + Δe j k z‖ ^ 2) * w z ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg (by positivity) (hw0 z)
  linarith

/-- **The weighted inequality along a frame, with zeroth-order perturbations.** Let `X = (X j)`
be vector fields on `V`, indexed by a finite linear order with as many elements as
`finrank ℂ V`, that are `C²` on an open set `D`, let `K ⊆ D` be a compact set at each point of
which the vectors `X j z` are linearly independent, and let `d j` and `e j k m` be complex
functions continuous on `D`. Write `δⱼ u = ∂_{X j} u - (∂_{X j} φ) u` and
`∂̄ₖ u = ∂̄u(·) (X k ·)`. Then there are `C ≥ 0` and `A ≥ 0`, chosen before the weight and the
functions, such that
`∫ Re L(ξ, ξ) e^{-φ} ≤ C (∫ |∑ⱼ δⱼ fⱼ + ∑ⱼ dⱼ fⱼ|² e^{-φ}
    + ∫ ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ + ∑ₘ e j k m fₘ|² e^{-φ}) + A ∫ ∑ⱼ |fⱼ|² e^{-φ}`
for every real `C²` weight `φ` and all `C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`, where
`L = leviForm φ z` and `ξ = ∑ⱼ fⱼ(z) • X j z`. -/
theorem exists_integral_leviForm_mul_exp_le_of_linearIndependent {ι : Type*}
    [Fintype ι] [LinearOrder ι] {X : ι → V → V} {D : Set V} (hD : IsOpen D)
    (hX : ∀ j, ContDiffOn ℝ 2 (X j) D) {K : Set V} (hK : IsCompact K) (hKD : K ⊆ D)
    (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
    (hcard : Fintype.card ι = Module.finrank ℂ V) {d : ι → V → ℂ}
    (hd : ∀ j, ContinuousOn (d j) D) {e : ι → ι → ι → V → ℂ}
    (he : ∀ j k m, ContinuousOn (e j k m) D) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ f : ι → V → ℂ,
      (∀ j, ContDiff ℝ 2 (f j)) → (∀ j, tsupport (f j) ⊆ K) →
      ∫ z, (leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re * Real.exp (-φ z) ∂μ ≤
        C * (∫ z, ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
              wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z) + ∑ j, d j z * f j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ +
          ∫ z, (∑ j, ∑ k with j < k, ‖conjWirtingerDeriv (f k) z (X j z) -
              conjWirtingerDeriv (f j) z (X k z) + ∑ m, e j k m z * f m z‖ ^ 2) *
            Real.exp (-φ z) ∂μ) +
        A * ∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ := by
  choose Y hY _ _ _ hYK using fun j ↦ (hX j).exists_contDiff_eventuallyEq_on_isCompact hK hD hKD
  have hYK {z : V} (hz : z ∈ K) (j : ι) : Y j z = X j z := (hYK j z hz).eq_of_nhds
  obtain ⟨C, hC, A, hA, h⟩ := exists_integral_leviForm_mul_exp_le_of_contDiff (μ := μ) hY hD hK
    hKD (fun z hz ↦ by simpa [hYK hz] using hli z hz) hcard hd he
  refine ⟨C, hC, A, hA, fun φ hφ f hf hfK ↦ ?_⟩
  have hξ (z : V) := (frame_terms_eq_of_eqOn hYK φ hfK z).1
  have hδ (z : V) := (frame_terms_eq_of_eqOn hYK φ hfK z).2.1
  have hc (z : V) := (frame_terms_eq_of_eqOn hYK φ hfK z).2.2
  simpa only [hξ, hδ, hc] using h φ hφ f hf hfK

/-- **The weighted inequality for a frame given by its coefficients, with zeroth-order
perturbations.** Let `b` be a basis of `V` indexed by a finite linear order, `D ⊆ V` open,
`a j k` complex functions that are `C²` on `D`, and let the vector fields `X j` satisfy
`X j z = ∑ₖ a j k z • b k` for `z ∈ D`. Let `K ⊆ D` be compact, with the matrix `(a j k z)ⱼₖ`
invertible at each point of `K`, and let `d j` and `e j k m` be complex functions continuous on
`D`. Then there are `C ≥ 0` and `A ≥ 0`, chosen before the weight and the functions, such that
`∫ Re L(ξ, ξ) e^{-φ} ≤ C (∫ |∑ⱼ δⱼ fⱼ + ∑ⱼ dⱼ fⱼ|² e^{-φ}
    + ∫ ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ + ∑ₘ e j k m fₘ|² e^{-φ}) + A ∫ ∑ⱼ |fⱼ|² e^{-φ}`
for every real `C²` weight `φ` and all `C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`, in the
notation of `SymplecticGeometry.exists_integral_leviForm_mul_exp_le_of_linearIndependent`. -/
theorem exists_integral_leviForm_mul_exp_le_of_det_ne_zero {ι : Type*}
    [Fintype ι] [LinearOrder ι] (b : Module.Basis ι ℂ V) {a : ι → ι → V → ℂ} {X : ι → V → V}
    {D : Set V} (hD : IsOpen D) (ha : ∀ j k, ContDiffOn ℝ 2 (a j k) D)
    (hXa : ∀ j, ∀ z ∈ D, X j z = ∑ k, a j k z • b k) {K : Set V} (hK : IsCompact K)
    (hKD : K ⊆ D) (hdet : ∀ z ∈ K, (Matrix.of fun j k ↦ a j k z).det ≠ 0) {d : ι → V → ℂ}
    (hd : ∀ j, ContinuousOn (d j) D) {e : ι → ι → ι → V → ℂ}
    (he : ∀ j k m, ContinuousOn (e j k m) D) :
    ∃ C ≥ 0, ∃ A ≥ 0, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ f : ι → V → ℂ,
      (∀ j, ContDiff ℝ 2 (f j)) → (∀ j, tsupport (f j) ⊆ K) →
      ∫ z, (leviForm φ z (∑ j, f j z • X j z) (∑ j, f j z • X j z)).re * Real.exp (-φ z) ∂μ ≤
        C * (∫ z, ‖∑ j, (wirtingerDeriv (f j) z (X j z) -
              wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z) + ∑ j, d j z * f j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ +
          ∫ z, (∑ j, ∑ k with j < k, ‖conjWirtingerDeriv (f k) z (X j z) -
              conjWirtingerDeriv (f j) z (X k z) + ∑ m, e j k m z * f m z‖ ^ 2) *
            Real.exp (-φ z) ∂μ) +
        A * ∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) ∂μ :=
  exists_integral_leviForm_mul_exp_le_of_linearIndependent hD (contDiffOn_frame b ha hXa) hK hKD
    (fun z hz ↦ b.linearIndependent_of_det_ne_zero (fun j ↦ hXa j z (hKD hz)) (hdet z hz))
    (Module.finrank_eq_card_basis b).symm hd he

end Perturbed

end SymplecticGeometry

end
