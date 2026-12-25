/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.VariationOfConstants

/-!
# Variation of constants for diagonal linear equations

A solution of the scalar equation `x' = -λ x + y` on `[s₀, ∞)` is given by variation of constants:
forward from `s₀`, as `x s = e^{-λ (s - s₀)} x s₀ + ∫_{s₀}^{s} e^{-λ (s - σ)} y σ dσ`, which is
Tau Ceti's `TauCeti.eq_exp_smul_apply_add_integral_of_hasDerivWithinAt` for the constant
coefficient `-λ`, and, when `λ < 0` and `x` is bounded, backward from `+∞`, as
`x s = -∫_{s}^{∞} e^{-λ (s - σ)} y σ dσ`.

Applied to the coefficients of a curve `u` in a real Hilbert space along a Hilbert basis `b`, for
the diagonal system `⟪b i, u⟫' = -λ_i ⟪b i, u⟫ + ⟪b i, g⟫` whose eigenvalues `λ_i` avoid the gap
`(-c, μ + c)`, these formulas give the norm bound
`‖u s‖ ≤ e^{-(μ + c)(s - s₀)} ‖u s₀‖ + ∫_{s₀}^{s} e^{-(μ + c)(s - σ)} ‖g σ‖ dσ`
`+ ∫_{s}^{∞} e^{-c (σ - s)} ‖g σ‖ dσ`,
for bounded `u` and bounded measurable `g`: the forward formula is used for the eigenvalues at
least `μ + c`, the backward one for those at most `-c`. This is the spectral step of the
exponential decay argument for solutions of linear Floer equations at a nondegenerate end, which
the library takes from [RobbinSalamon2001] and [Salamon1999]. Here the norm is bounded through
the finite partial sums of the squares of the coefficients, by the Cauchy–Schwarz and Bessel
inequalities (`Orthonormal.abs_sum_mul_mul_inner_le`), rather than through an integral with
values in `ℓ²`, so no separability of the Hilbert space is needed.

## Main results

* `SymplecticGeometry.eq_neg_integral_Ioi_of_hasDerivWithinAt`: the backward formula.
* `Orthonormal.abs_sum_mul_mul_inner_le`: the Cauchy–Schwarz and Bessel inequalities together.
* `HilbertBasis.norm_le_of_hasDerivWithinAt_inner`: the norm bound for a diagonal system with a
  spectral gap.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

open MeasureTheory Set Filter Topology Real

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `σ ↦ e^{-λ (s - σ)} x σ` along a solution of `x' = -λ x + y` is
`e^{-λ (s - σ)} y σ`. -/
private theorem hasDerivWithinAt_exp_smul {x y : ℝ → E} {lam s σ : ℝ} {t : Set ℝ}
    (hx : HasDerivWithinAt x (-lam • x σ + y σ) t σ) :
    HasDerivWithinAt (fun σ ↦ Real.exp (-lam * (s - σ)) • x σ)
      (Real.exp (-lam * (s - σ)) • y σ) t σ := by
  have he : HasDerivWithinAt (fun σ ↦ Real.exp (-lam * (s - σ)))
      (Real.exp (-lam * (s - σ)) * lam) t σ := by
    have := ((hasDerivAt_id σ).const_sub s).const_mul (-lam) |>.exp
    exact (this.congr_deriv (by simp)).hasDerivWithinAt
  convert he.smul hx using 1
  module

variable [CompleteSpace E]

/-- **Variation of constants**, backward: if `λ < 0`, a bounded solution of `x' = -λ x + y` on
`[s₀, ∞)` satisfies `x s = -∫_{s}^{∞} e^{-λ (s - σ)} y σ dσ` for `s ≥ s₀`, provided that the
integrand is integrable. -/
theorem eq_neg_integral_Ioi_of_hasDerivWithinAt {x y : ℝ → E} {lam s₀ s : ℝ} (hlam : lam < 0)
    (hx : ∀ σ ∈ Ici s₀, HasDerivWithinAt x (-lam • x σ + y σ) (Ici s₀) σ)
    (hxb : ∃ M, ∀ σ ∈ Ici s₀, ‖x σ‖ ≤ M)
    (hy : IntegrableOn (fun σ ↦ Real.exp (-lam * (s - σ)) • y σ) (Ioi s)) (hs : s₀ ≤ s) :
    x s = -∫ σ in Ioi s, Real.exp (-lam * (s - σ)) • y σ := by
  obtain ⟨M, hM⟩ := hxb
  have hφ : ∀ σ ∈ Ici s₀, HasDerivWithinAt (fun σ ↦ Real.exp (-lam * (s - σ)) • x σ)
      (Real.exp (-lam * (s - σ)) • y σ) (Ici s₀) σ :=
    fun σ hσ ↦ hasDerivWithinAt_exp_smul (hx σ hσ)
  have hlim : Tendsto (fun σ ↦ Real.exp (-lam * (s - σ)) • x σ) atTop (𝓝 0) := by
    have he : Tendsto (fun σ ↦ Real.exp (-lam * (s - σ)) * M) atTop (𝓝 0) := by
      have : Tendsto (fun σ ↦ -lam * (s - σ)) atTop atBot := by
        have h1 : Tendsto (fun σ : ℝ ↦ σ - s) atTop atTop := tendsto_atTop_add_const_right _ _
          tendsto_id
        convert h1.const_mul_atTop_of_neg hlam using 2
        ring
      simpa using (Real.tendsto_exp_atBot.comp this).mul_const M
    refine squeeze_zero_norm' ?_ he
    filter_upwards [eventually_ge_atTop s₀] with σ hσ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hM σ hσ) (Real.exp_pos _).le
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hφ s hs).continuousWithinAt.mono (Ici_subset_Ici.2 hs))
    (fun σ hσ ↦ (hφ σ (hs.trans hσ.le)).hasDerivAt (Ici_mem_nhds (hs.trans_lt hσ))) hy hlim
  rw [h]
  simp

end SymplecticGeometry

open scoped RealInnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Cauchy–Schwarz and Bessel inequalities together: for an orthonormal family `v` and weights
`w i` of absolute value at most `W`, the sum `∑ i ∈ T, a i * (w i * ⟪v i, z⟫)` is bounded by the
Euclidean norm of `a` on `T` times `W * ‖z‖`. -/
theorem Orthonormal.abs_sum_mul_mul_inner_le {v : ι → H} (hv : Orthonormal ℝ v)
    (T : Finset ι) (a w : ι → ℝ) {W : ℝ} (hW : 0 ≤ W) (hw : ∀ i ∈ T, |w i| ≤ W) (z : H) :
    |∑ i ∈ T, a i * (w i * ⟪v i, z⟫)| ≤ √(∑ i ∈ T, a i ^ 2) * (W * ‖z‖) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ W * ‖z‖), ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  gcongr
  calc ∑ i ∈ T, (w i * ⟪v i, z⟫) ^ 2 ≤ ∑ i ∈ T, W ^ 2 * ‖⟪v i, z⟫‖ ^ 2 := by
        gcongr with i hi
        rw [mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hw i hi)).1 (abs_le.1 (hw i hi)).2)
          (sq_nonneg _)
    _ ≤ (W * ‖z‖) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
        gcongr
        exact hv.sum_inner_products_le z

/-- A function that is a.e.-strongly measurable and bounded on `[s₀, ∞)` is integrable on
`(s₀, s]`. -/
private theorem intervalIntegrable_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {s₀ s M : ℝ} (hs : s₀ ≤ s)
    (hf : AEStronglyMeasurable f (volume.restrict (Ici s₀))) (hfM : ∀ σ ∈ Ici s₀, ‖f σ‖ ≤ M) :
    IntervalIntegrable f volume s₀ s := by
  have hIoc : Ioc s₀ s ⊆ Ici s₀ := Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  exact IntegrableOn.of_bound measure_Ioc_lt_top (hf.mono_set hIoc) M
    (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ hfM σ (hIoc hσ))

/-- The product of a continuous function bounded by `e^{-c (σ - s)}` on `[s, ∞)`, with `c > 0`,
and of a function that is a.e.-strongly measurable and bounded on `[s₀, ∞) ⊇ (s, ∞)` is
integrable on `(s, ∞)`. -/
private theorem integrableOn_Ioi_mul {w f : ℝ → ℝ} {c s₀ s M : ℝ} (hc : 0 < c) (hs : s₀ ≤ s)
    (hwCont : Continuous w) (hw : ∀ σ, s ≤ σ → |w σ| ≤ Real.exp (-c * (σ - s)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ici s₀))) (hfM : ∀ σ ∈ Ici s₀, ‖f σ‖ ≤ M) :
    IntegrableOn (fun σ ↦ w σ * f σ) (Ioi s) := by
  have hIoi : Ioi s ⊆ Ici s₀ := Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hs)
  have hint : IntegrableOn (fun σ ↦ M * Real.exp (-c * (σ - s))) (Ioi s) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) s).const_mul
      (M * Real.exp (c * s))) (fun σ _ ↦ ?_) measurableSet_Ioi
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  refine hint.mono' (hwCont.aestronglyMeasurable.mul (hf.mono_set hIoi))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ ↦ ?_)
  rw [norm_mul, mul_comm M, Real.norm_eq_abs]
  exact mul_le_mul (hw σ hσ.le) (hfM σ (hIoi hσ)) (norm_nonneg _) (Real.exp_pos _).le

namespace HilbertBasis

/-- The partial sums of the squares of the coefficients of `u s` along `b`, when each coefficient
is given by variation of constants with weights `w` forward and `w'` backward, are at most their
square root times the right-hand side of `HilbertBasis.norm_le_of_hasDerivWithinAt_inner`. -/
private theorem sum_sq_inner_le (b : HilbertBasis ι ℝ H) {w w' : ι → ℝ → ℝ}
    {γ c s₀ s M : ℝ} {u g : ℝ → H} (hc : 0 < c) (hs : s₀ ≤ s)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ici s₀))) (hgM : ∀ σ ∈ Ici s₀, ‖g σ‖ ≤ M)
    (hwCont : ∀ i, Continuous (w i)) (hw : ∀ i, ∀ σ ≤ s, |w i σ| ≤ Real.exp (-γ * (s - σ)))
    (hw'Cont : ∀ i, Continuous (w' i)) (hw' : ∀ i σ, s ≤ σ → |w' i σ| ≤ Real.exp (-c * (σ - s)))
    (hmode : ∀ i, ⟪b i, u s⟫ = w i s₀ * ⟪b i, u s₀⟫ +
      (∫ σ in s₀..s, w i σ * ⟪b i, g σ⟫) - ∫ σ in Ioi s, w' i σ * ⟪b i, g σ⟫) (T : Finset ι) :
    ∑ i ∈ T, ⟪b i, u s⟫ ^ 2 ≤ √(∑ i ∈ T, ⟪b i, u s⟫ ^ 2) *
      (Real.exp (-γ * (s - s₀)) * ‖u s₀‖ + (∫ σ in s₀..s, Real.exp (-γ * (s - σ)) * ‖g σ‖) +
        ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖) := by
  set N := √(∑ i ∈ T, ⟪b i, u s⟫ ^ 2)
  have hy : ∀ i, AEStronglyMeasurable (fun σ ↦ ⟪b i, g σ⟫) (volume.restrict (Ici s₀)) :=
    fun i ↦ AEStronglyMeasurable.inner aestronglyMeasurable_const hgm
  have hyM : ∀ i, ∀ σ ∈ Ici s₀, ‖⟪b i, g σ⟫‖ ≤ M := fun i σ hσ ↦
    (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hgM σ hσ)
  have hexp : ∑ i ∈ T, ⟪b i, u s⟫ ^ 2 = ∑ i ∈ T, ⟪b i, u s⟫ * (w i s₀ * ⟪b i, u s₀⟫) +
      (∫ σ in s₀..s, ∑ i ∈ T, ⟪b i, u s⟫ * (w i σ * ⟪b i, g σ⟫)) -
      ∫ σ in Ioi s, ∑ i ∈ T, ⟪b i, u s⟫ * (w' i σ * ⟪b i, g σ⟫) := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
        (((intervalIntegrable_of_norm_le hs (hy i) (hyM i)).continuousOn_mul
          (hwCont i).continuousOn).const_mul _),
      integral_finsetSum T fun i _ ↦
        ((integrableOn_Ioi_mul hc hs (hw'Cont i) (hw' i) (hy i) (hyM i)).const_mul _),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq]
    nth_rewrite 2 [hmode i]
    rw [intervalIntegral.integral_const_mul, integral_const_mul]
    ring
  have h1 := (le_abs_self _).trans (b.orthonormal.abs_sum_mul_mul_inner_le T
    (fun i ↦ ⟪b i, u s⟫) (fun i ↦ w i s₀) (Real.exp_pos _).le (fun i _ ↦ hw i s₀ hs) (u s₀))
  have h2 : (∫ σ in s₀..s, ∑ i ∈ T, ⟪b i, u s⟫ * (w i σ * ⟪b i, g σ⟫)) ≤
      N * ∫ σ in s₀..s, Real.exp (-γ * (s - σ)) * ‖g σ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le hs
      (ae_of_all _ fun σ hσ ↦ ?_) (((intervalIntegrable_of_norm_le hs hgm.norm
        (by simpa using hgM)).continuousOn_mul (by fun_prop)).const_mul N))
    rw [Real.norm_eq_abs]
    exact b.orthonormal.abs_sum_mul_mul_inner_le T _ _ (Real.exp_pos _).le
      (fun i _ ↦ hw i σ hσ.2) _
  have h3 : -∫ σ in Ioi s, ∑ i ∈ T, ⟪b i, u s⟫ * (w' i σ * ⟪b i, g σ⟫) ≤
      N * ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖ := by
    rw [← integral_const_mul]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrableOn_Ioi_mul hc hs
      (by fun_prop) (fun σ _ ↦ (abs_of_pos (Real.exp_pos _)).le) hgm.norm
      (by simpa using hgM)).const_mul N)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact b.orthonormal.abs_sum_mul_mul_inner_le T _ _ (Real.exp_pos _).le
      (fun i _ ↦ hw' i σ (le_of_lt hσ)) _
  rw [hexp]
  linarith [mul_add N (Real.exp (-γ * (s - s₀)) * ‖u s₀‖ +
    (∫ σ in s₀..s, Real.exp (-γ * (s - σ)) * ‖g σ‖)) (∫ σ in Ioi s,
      Real.exp (-c * (σ - s)) * ‖g σ‖), mul_add N (Real.exp (-γ * (s - s₀)) * ‖u s₀‖)
    (∫ σ in s₀..s, Real.exp (-γ * (s - σ)) * ‖g σ‖)]

/-- **Variation of constants in a Hilbert basis.** Let `b` be a Hilbert basis of a real Hilbert
space, and let `u` and `g` be curves with `⟪b i, u⟫' = -λ_i ⟪b i, u⟫ + ⟪b i, g⟫` on `[s₀, ∞)`
for every `i`, where no `λ_i` lies in the open interval `(-c, μ + c)`, with `c > 0`. If `u` is
bounded and `g` is bounded and a.e.-strongly measurable on `[s₀, ∞)`, then for `s ≥ s₀`,
`‖u s‖ ≤ e^{-(μ + c)(s - s₀)} ‖u s₀‖ + ∫_{s₀}^{s} e^{-(μ + c)(s - σ)} ‖g σ‖ dσ`
`+ ∫_{s}^{∞} e^{-c (σ - s)} ‖g σ‖ dσ`. -/
theorem norm_le_of_hasDerivWithinAt_inner (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {μ c s₀ : ℝ}
    (hc : 0 < c) (hgap : ∀ i, lam i ≤ -c ∨ μ + c ≤ lam i) {u g : ℝ → H}
    (hu : ∃ M, ∀ s ∈ Ici s₀, ‖u s‖ ≤ M) (hgm : AEStronglyMeasurable g (volume.restrict (Ici s₀)))
    (hg : ∃ M, ∀ s ∈ Ici s₀, ‖g s‖ ≤ M)
    (hderiv : ∀ i, ∀ s ∈ Ici s₀, HasDerivWithinAt (fun s ↦ ⟪b i, u s⟫)
      (-lam i * ⟪b i, u s⟫ + ⟪b i, g s⟫) (Ici s₀) s)
    {s : ℝ} (hs : s₀ ≤ s) :
    ‖u s‖ ≤ Real.exp (-(μ + c) * (s - s₀)) * ‖u s₀‖ +
      (∫ σ in s₀..s, Real.exp (-(μ + c) * (s - σ)) * ‖g σ‖) +
      ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖ := by
  classical
  obtain ⟨Mu, hMu⟩ := hu
  obtain ⟨Mg, hMg⟩ := hg
  have hy : ∀ i, AEStronglyMeasurable (fun σ ↦ ⟪b i, g σ⟫) (volume.restrict (Ici s₀)) :=
    fun i ↦ AEStronglyMeasurable.inner aestronglyMeasurable_const hgm
  have hnorm : ∀ (v : ℝ → H) (M : ℝ), (∀ σ ∈ Ici s₀, ‖v σ‖ ≤ M) →
      ∀ i, ∀ σ ∈ Ici s₀, ‖⟪b i, v σ⟫‖ ≤ M := fun v M hM i σ hσ ↦
    (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hM σ hσ)
  -- The weights of the forward and the backward formulas.
  let w : ι → ℝ → ℝ := fun i σ ↦ if μ + c ≤ lam i then Real.exp (-lam i * (s - σ)) else 0
  let w' : ι → ℝ → ℝ := fun i σ ↦ if μ + c ≤ lam i then 0 else Real.exp (-lam i * (s - σ))
  have hwCont : ∀ i, Continuous (w i) := fun i ↦ by simp only [w]; split_ifs <;> fun_prop
  have hw'Cont : ∀ i, Continuous (w' i) := fun i ↦ by simp only [w']; split_ifs <;> fun_prop
  have hw : ∀ i, ∀ σ ≤ s, |w i σ| ≤ Real.exp (-(μ + c) * (s - σ)) := fun i σ hσ ↦ by
    simp only [w]
    split_ifs with h
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    · simpa using (Real.exp_pos _).le
  have hw' : ∀ i σ, s ≤ σ → |w' i σ| ≤ Real.exp (-c * (σ - s)) := fun i σ hσ ↦ by
    simp only [w']
    split_ifs with h
    · simpa using (Real.exp_pos _).le
    · rw [abs_of_pos (Real.exp_pos _)]
      have := (hgap i).resolve_right h
      exact Real.exp_le_exp.2 (by nlinarith)
  -- Each coefficient is given by one of the two variation of constants formulas.
  have hmode : ∀ i, ⟪b i, u s⟫ = w i s₀ * ⟪b i, u s₀⟫ +
      (∫ σ in s₀..s, w i σ * ⟪b i, g σ⟫) - ∫ σ in Ioi s, w' i σ * ⟪b i, g σ⟫ := fun i ↦ by
    by_cases h : μ + c ≤ lam i
    · -- The forward formula is Tau Ceti's, for the constant coefficient `-λ_i`.
      have hexp : ∀ t x : ℝ, NormedSpace.exp (t • (-lam i • ContinuousLinearMap.id ℝ ℝ)) x =
          Real.exp (-lam i * t) * x := fun t x ↦ by
        rw [smul_smul, ← ContinuousLinearMap.one_def, ← Algebra.algebraMap_eq_smul_one,
          ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, mul_comm]
        simp
      have := TauCeti.eq_exp_smul_apply_add_integral_of_hasDerivWithinAt hs
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
          (intervalIntegrable_of_norm_le hs (hy i) (hnorm g Mg hMg i)))
        (B := -lam i • ContinuousLinearMap.id ℝ ℝ) fun σ hσ ↦ by
          simpa using (hderiv i σ hσ.1).mono Icc_subset_Ici_self
      simp only [hexp] at this
      simp [w, w', h, this]
    · have hl : lam i < 0 := ((hgap i).resolve_right h).trans_lt (neg_neg_of_pos hc)
      have hint := integrableOn_Ioi_mul hc hs (hw'Cont i) (hw' i) (hy i) (hnorm g Mg hMg i)
      simp only [w', h, ite_false] at hint
      have := SymplecticGeometry.eq_neg_integral_Ioi_of_hasDerivWithinAt hl (hderiv i)
        ⟨Mu, hnorm u Mu hMu i⟩ hint hs
      simp only [w, w', h, ite_false, zero_mul, smul_eq_mul] at this ⊢
      rw [this]
      simp
  set R := Real.exp (-(μ + c) * (s - s₀)) * ‖u s₀‖ +
    (∫ σ in s₀..s, Real.exp (-(μ + c) * (s - σ)) * ‖g σ‖) +
    ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖
  have hR0 : 0 ≤ R := add_nonneg (add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hs fun σ _ ↦ by positivity))
    (setIntegral_nonneg measurableSet_Ioi fun σ _ ↦ by positivity)
  -- Every finite partial sum of the squares of the coefficients is at most `R ^ 2`.
  have hT : ∀ T : Finset ι, ∑ i ∈ T, ⟪b i, u s⟫ ^ 2 ≤ R ^ 2 := fun T ↦ by
    have hle := b.sum_sq_inner_le hc hs hgm hMg hwCont hw hw'Cont hw' hmode T
    set N := √(∑ i ∈ T, ⟪b i, u s⟫ ^ 2)
    have hsq : ∑ i ∈ T, ⟪b i, u s⟫ ^ 2 = N ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
    rw [hsq, sq] at hle ⊢
    rw [← sq]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
    rcases (Real.sqrt_nonneg _).eq_or_lt with h0 | hpos
    · exact h0 ▸ hR0
    · exact le_of_mul_le_mul_left hle hpos
  have hsum : ‖u s‖ ^ 2 = ∑' i, ⟪b i, u s⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner]
    congr 1
    ext i
    rw [sq, real_inner_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).1
    (hsum ▸ Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg _) hT)

end HilbertBasis

end
