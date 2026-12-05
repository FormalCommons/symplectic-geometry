/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import SymplecticGeometry.Analysis.Complex.Wirtinger.WeightedIntegrationByParts
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.MeasureTheory.Integral.Bochner.CauchySchwarz
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# The weighted `L²` inequality along a frame of vector fields

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let
`X = (X j)` be `C²` vector fields, as many as `finrank ℂ V`, that are linearly independent at each
point of a compact set `K`. For a real `C²` weight `φ` and `C²` functions `fⱼ` supported in `K`,
the weighted identity `TauCeti.integral_norm_sq_sum_add_sum_norm_sq_mul_exp_eq_add` along `X`
holds up to lower-order terms. This file bounds them in `L²(e^{-φ} μ)` by `‖f‖` times
`‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + ‖(∂̄ₖ fⱼ)ⱼₖ‖`, with a constant that depends only on `X` and `K`, which
turns the identity into the inequality behind Hörmander's estimate for a varying frame.

## Main results

* `TauCeti.exists_norm_sum_sum_weightedPairingRemainder_le_sqrt_of_linearIndependent`: the
  pointwise bound `TauCeti.exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent`
  of the lower-order integrand, written with the pointwise `ℓ²` norms `|f| = (∑ⱼ |fⱼ|²)^{1/2}`
  and `(∑ⱼₖ |∂̄ₖ fⱼ|²)^{1/2}`.
* `TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`: there is
  `C ≥ 0`, chosen before `φ` and `f`, with
  `∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
    + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + ‖(∂̄ₖ fⱼ)ⱼₖ‖)`.
  The identity writes the difference of the two integrals as `Re ∑ⱼₖ Rⱼₖ`; the pointwise bound,
  integrated over `K`, and the weighted Cauchy–Schwarz inequality
  `MeasureTheory.integral_mul_mul_le_sqrt_mul_sqrt` bound `|∑ⱼₖ Rⱼₖ|`.
* `TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent'`: the
  weaker inequality in which the norm of `(∂̄ⱼ fₖ - ∂̄ₖ fⱼ)_{j<k}` is also added inside the
  bracket.
* `TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_contDiffOn`: the same
  inequality for fields that are only `C²` on an open neighbourhood `D` of `K`, by multiplying
  them with a smooth cutoff (`IsCompact.exists_contDiff_cutoff`) that is `1` on `K` and
  supported in `D`, which makes them `C²` on `V`
  (`ContDiffOn.contDiff_smul_of_tsupport_subset`).
* `TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_det_ne_zero`: the inequality
  for the frame `X j = ∑ₖ a j k • b k` of a basis `b`, with coefficients `C²` on `D` whose
  matrix is invertible at each point of `K`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Complex ComplexConjugate MeasureTheory SymplecticGeometry

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

section Pointwise

variable [FiniteDimensional ℂ V]

/-- **The pointwise bound for the lower-order terms, in `ℓ²` form.** In the setting of
`TauCeti.exists_norm_sum_sum_weightedPairingRemainder_le_of_linearIndependent`, with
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

/-- **The weighted inequality along a frame of vector fields, with lower-order errors.** Let
`X = (X j)` be a family of `C²` vector fields on `V`, indexed by a finite linear order with as
many elements as `finrank ℂ V`, and `K ⊆ V` a compact set at each point of which the vectors
`X j z` are linearly independent. Write `δⱼ u = ∂_{X j} u - (∂_{X j} φ) u` and
`∂̄ₖ u = ∂̄u(·) (X k ·)`, and let `‖g‖` be the norm of `L²(e^{-φ} μ)`. Then there is `C ≥ 0`,
chosen before the weight and the functions, such that for every real `C²` weight `φ` and all
`C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`,
`∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
  + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + (∫ ∑ⱼₖ |∂̄ₖ fⱼ|² e^{-φ})^{1/2})`,
where `L = leviForm φ z`, `ξ = ∑ⱼ fⱼ(z) • X j z` and `‖f‖² = ∫ ∑ⱼ |fⱼ|² e^{-φ}`. -/
theorem exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent {ι : Type*}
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
  -- Regularity.
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hX1 (j : ι) : ContDiff ℝ 1 (X j) := (hX j).of_le (by norm_num)
  have hf1 (j : ι) : ContDiff ℝ 1 (f j) := (hf j).of_le (by norm_num)
  have hcw {g : V → ℂ} {Z : V → V} (hg : ContDiff ℝ 1 g) (hZ : ContDiff ℝ 1 Z) :
      Continuous fun z ↦ wirtingerDeriv g z (Z z) :=
    (hg.wirtingerDeriv_apply_of_contDiff (m := 0) (by norm_num) (hZ.of_le (by norm_num))).continuous
  have hfc' (j : ι) : Continuous (f j) := (hf j).continuous
  have hA (j k : ι) : Continuous (A j k) :=
    ((hf1 j).conjWirtingerDeriv_apply_of_contDiff (m := 0) (by norm_num)
      ((hX1 k).of_le (by norm_num))).continuous
  have hδ (k : ι) : Continuous (δ k) :=
    (hcw (hf1 k) (hX1 k)).sub ((hcw (ofRealCLM.contDiff.comp hφ1) (hX1 k)).mul (hfc' k))
  have hr (j k : ι) : Continuous (r j k) :=
    continuous_weightedPairingRemainder hφ1 (hX1 j) (hX k) (hf1 j) (hf1 k)
  have he : Continuous e := Real.continuous_exp.comp hφ.continuous.neg
  have he0 (z : V) : 0 ≤ e z := (Real.exp_pos _).le
  -- Everything below vanishes off `K`.
  have hK' {z : V} (hz : z ∉ K) (j : ι) : z ∉ tsupport (f j) := fun hm ↦ hz (hfK j hm)
  have hf0 {z : V} (hz : z ∉ K) (j : ι) : f j z = 0 := image_eq_zero_of_notMem_tsupport (hK' hz j)
  have hr0 {z : V} (hz : z ∉ K) (j k : ι) : r j k z = 0 :=
    weightedPairingRemainder_eq_zero (hf0 hz j) (hf0 hz k)
  have hw0 {z : V} (hz : z ∉ K) (j : ι) : wirtingerDeriv (f j) z = 0 :=
    wirtingerDeriv_of_notMem_tsupport (hK' hz j)
  have hc0 {z : V} (hz : z ∉ K) (j : ι) : conjWirtingerDeriv (f j) z = 0 :=
    conjWirtingerDeriv_of_notMem_tsupport (hK' hz j)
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

/-- **The weighted inequality along a frame, with the antisymmetric part in the bracket.** The
inequality `TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`,
weakened by adding `(∫ ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|² e^{-φ})^{1/2}` inside the bracket: there is
`C ≥ 0`, chosen before `φ` and `f`, such that
`∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
  + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + (∫ ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|² e^{-φ})^{1/2}
    + (∫ ∑ⱼₖ |∂̄ₖ fⱼ|² e^{-φ})^{1/2})`
for every real `C²` weight `φ` and all `C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`. -/
theorem exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent' {ι : Type*}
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
            √(∫ z, (∑ j, ∑ k with j < k,
              ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
                Real.exp (-φ z) ∂μ) +
            √(∫ z, (∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
              Real.exp (-φ z) ∂μ)) := by
  obtain ⟨C, hC, h⟩ :=
    exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent (μ := μ) hX hK hli
      hcard
  refine ⟨C, hC, fun φ hφ f hf hfK ↦ (h φ hφ f hf hfK).trans ?_⟩
  gcongr _ + _ * (?_ + _)
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- **The weighted inequality along a frame that is `C²` near `K`.** The inequality
`TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent'` holds as
well when the vector fields `X j` are only `C²` on an open set `D ⊇ K`: there is `C ≥ 0`, chosen
before `φ` and `f`, such that the inequality holds for every real `C²` weight `φ` and all `C²`
functions `fⱼ` with `tsupport fⱼ ⊆ K`. The integrands only see the values of `X` at points of
`K`, or vanish, so the fields may be replaced by their product with a smooth cutoff that is `1`
on `K` and supported in `D`. -/
theorem exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_contDiffOn {ι : Type*}
    [Fintype ι] [LinearOrder ι] {X : ι → V → V} {D : Set V} (hD : IsOpen D)
    (hX : ∀ j, ContDiffOn ℝ 2 (X j) D) {K : Set V}
    (hK : IsCompact K) (hKD : K ⊆ D) (hli : ∀ z ∈ K, LinearIndependent ℂ fun j ↦ X j z)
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
            √(∫ z, (∑ j, ∑ k with j < k,
              ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
                Real.exp (-φ z) ∂μ) +
            √(∫ z, (∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
              Real.exp (-φ z) ∂μ)) := by
  obtain ⟨χ, hχ, -, hχ1, -, hχD⟩ := hK.exists_contDiff_cutoff hD hKD
  set Y : ι → V → V := fun j z ↦ χ z • X j z
  have hY (j : ι) : ContDiff ℝ 2 (Y j) :=
    (hX j).contDiff_smul_of_tsupport_subset hD (hχ.of_le (by norm_num)).contDiffOn hχD
  have hYK {z : V} (hz : z ∈ K) (j : ι) : Y j z = X j z := by
    simp [Y, show χ z = 1 from interior_subset (hχ1 hz)]
  obtain ⟨C, hC, h⟩ :=
    exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent' (μ := μ) hY hK
      (fun z hz ↦ by simpa [hYK hz] using hli z hz) hcard
  refine ⟨C, hC, fun φ hφ f hf hfK ↦ ?_⟩
  have hK' {z : V} (hz : z ∉ K) (j : ι) : z ∉ tsupport (f j) := fun hm ↦ hz (hfK j hm)
  have key (z : V) (hz : z ∉ K) (j : ι) : f j z = 0 ∧ wirtingerDeriv (f j) z = 0 ∧
      conjWirtingerDeriv (f j) z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (hK' hz j), wirtingerDeriv_of_notMem_tsupport (hK' hz j),
      conjWirtingerDeriv_of_notMem_tsupport (hK' hz j)⟩
  have hξ (z : V) : ∑ j, f j z • Y j z = ∑ j, f j z • X j z := by
    by_cases hz : z ∈ K
    · simp only [hYK hz]
    · simp [fun j ↦ (key z hz j).1]
  have hδ (z : V) (j : ι) : wirtingerDeriv (f j) z (Y j z) -
      wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Y j z) * f j z = wirtingerDeriv (f j) z (X j z) -
      wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (X j z) * f j z := by
    by_cases hz : z ∈ K
    · simp only [hYK hz]
    · simp [(key z hz j).1, (key z hz j).2.1]
  have hc (z : V) (j k : ι) : conjWirtingerDeriv (f j) z (Y k z) =
      conjWirtingerDeriv (f j) z (X k z) := by
    by_cases hz : z ∈ K
    · simp only [hYK hz]
    · simp [(key z hz j).2.2]
  simpa only [hξ, hδ, hc] using h φ hφ f hf hfK

/-- **The weighted inequality for a frame given by its coefficients.** Let `b` be a basis of `V`
indexed by a finite linear order, `D ⊆ V` open, and `a j k` complex functions that are `C²` on
`D`, and let the vector fields `X j` satisfy `X j z = ∑ₖ a j k z • b k` for `z ∈ D`. If
`K ⊆ D` is compact and the matrix `(a j k z)ⱼₖ` is invertible at each point of `K`, then there
is `C ≥ 0`, chosen before the weight and the functions, such that
`∫ (Re L(ξ, ξ) + ∑ⱼₖ |∂̄ₖ fⱼ|²) e^{-φ} ≤ ∫ (|∑ⱼ δⱼ fⱼ|² + ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|²) e^{-φ}
  + C ‖f‖ (‖f‖ + ‖∑ⱼ δⱼ fⱼ‖ + (∫ ∑_{j<k} |∂̄ⱼ fₖ - ∂̄ₖ fⱼ|² e^{-φ})^{1/2}
    + (∫ ∑ⱼₖ |∂̄ₖ fⱼ|² e^{-φ})^{1/2})`
for every real `C²` weight `φ` and all `C²` functions `fⱼ` with `tsupport fⱼ ⊆ K`, in the
notation of `TauCeti.exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_linearIndependent`. -/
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
            √(∫ z, (∑ j, ∑ k with j < k,
              ‖conjWirtingerDeriv (f k) z (X j z) - conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
                Real.exp (-φ z) ∂μ) +
            √(∫ z, (∑ j, ∑ k, ‖conjWirtingerDeriv (f j) z (X k z)‖ ^ 2) *
              Real.exp (-φ z) ∂μ)) := by
  refine exists_integral_leviForm_add_sum_norm_sq_mul_exp_le_of_contDiffOn hD (fun j ↦ ?_) hK hKD
    (fun z hz ↦ ?_) (Module.finrank_eq_card_basis b).symm
  · have : ContDiffOn ℝ 2 (fun z ↦ ∑ k, a j k z • b k) D :=
      ContDiffOn.sum fun k _ ↦ (ha j k).smul contDiffOn_const
    exact this.congr fun z hz ↦ hXa j z hz
  · have hrow := Matrix.linearIndependent_rows_of_det_ne_zero (hdet z hz)
    have := hrow.map' b.equivFun.symm.toLinearMap b.equivFun.symm.ker
    convert this using 1
    funext j
    simp [hXa j z (hKD hz), b.equivFun_symm_apply]

end Estimate

end TauCeti

end
