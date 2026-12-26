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
import SymplecticGeometry.Analysis.InnerProductSpace.Orthonormal
import SymplecticGeometry.Analysis.ODE.Linear
import SymplecticGeometry.Analysis.ODE.ExpKernelInequality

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
exponential decay argument for solutions of linear Floer equations at a nondegenerate end, for
which the library cites [RobbinSalamon2001] and [Salamon1999]. Here the norm is bounded through
the finite partial sums of the squares of the coefficients, by the Cauchy–Schwarz and Bessel
inequalities (`Orthonormal.abs_sum_mul_mul_inner_le`) and Parseval's identity
(`HilbertBasis.norm_le_of_sum_norm_inner_sq_le`), rather than through an integral with values in
`ℓ²`, so no separability of the Hilbert space is needed.

## Main results

* `SymplecticGeometry.eq_neg_integral_Ioi_of_hasDerivWithinAt`: the backward formula.
* `HilbertBasis.norm_le_of_hasDerivWithinAt_inner`: the norm bound for a diagonal system with a
  spectral gap.
* `HilbertBasis.exists_norm_le_mul_exp_of_hasDerivWithinAt_inner`: exponential decay at the rate
  `μ` of a bounded solution whose right-hand side satisfies `‖g s‖ ≤ ε s ‖u s‖ + C e^{-ν s}` for
  `s` large, with `ε → 0` and `μ ≤ ν`, from the norm bound and
  `SymplecticGeometry.exists_le_mul_exp_neg_of_le_integral_exp_kernel`.

No copy of Salamon's lectures [Salamon1999] that is legally free to read was found, so nothing
in this file was compared with them.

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

/-- **Variation of constants**, forward, for the scalar equation `x' = -λ x + y` on `[s₀, s]`:
`x s = e^{-λ (s - s₀)} x s₀ + ∫_{s₀}^{s} e^{-λ (s - σ)} y σ dσ`. -/
private theorem eq_exp_mul_add_integral_of_hasDerivWithinAt {x y : ℝ → ℝ} {lam s₀ s : ℝ}
    (hs : s₀ ≤ s) (hy : IntegrableOn y (Icc s₀ s))
    (hx : ∀ σ ∈ Icc s₀ s, HasDerivWithinAt x (-lam * x σ + y σ) (Icc s₀ s) σ) :
    x s = Real.exp (-lam * (s - s₀)) * x s₀ + ∫ σ in s₀..s, Real.exp (-lam * (s - σ)) * y σ := by
  have := TauCeti.eq_exp_smul_apply_add_integral_of_hasDerivWithinAt hs hy
    (B := -lam • ContinuousLinearMap.id ℝ ℝ) fun σ hσ ↦ by simpa using hx σ hσ
  simpa [ContinuousLinearMap.exp_smul_smul_id_apply, mul_comm] using this

variable [CompleteSpace E]

/-- **Variation of constants**, backward: if `λ < 0`, a bounded solution of `x' = -λ x + y` on
`[s, ∞)` satisfies `x s = -∫_{s}^{∞} e^{-λ (s - σ)} y σ dσ`, provided that the integrand is
integrable. -/
theorem eq_neg_integral_Ioi_of_hasDerivWithinAt {x y : ℝ → E} {lam s : ℝ} (hlam : lam < 0)
    (hx : ∀ σ ∈ Ici s, HasDerivWithinAt x (-lam • x σ + y σ) (Ici s) σ)
    (hxb : ∃ M, ∀ σ ∈ Ici s, ‖x σ‖ ≤ M)
    (hy : IntegrableOn (fun σ ↦ Real.exp (-lam * (s - σ)) • y σ) (Ioi s)) :
    x s = -∫ σ in Ioi s, Real.exp (-lam * (s - σ)) • y σ := by
  obtain ⟨M, hM⟩ := hxb
  have hφ : ∀ σ ∈ Ici s, HasDerivWithinAt (fun σ ↦ Real.exp (-lam * (s - σ)) • x σ)
      (Real.exp (-lam * (s - σ)) • y σ) (Ici s) σ :=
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
    filter_upwards [eventually_ge_atTop s] with σ hσ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hM σ hσ) (Real.exp_pos _).le
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hφ s (mem_Ici.2 le_rfl)).continuousWithinAt
    (fun σ hσ ↦ (hφ σ hσ.le).hasDerivAt (Ici_mem_nhds hσ)) hy hlim
  rw [h]
  simp

end SymplecticGeometry

open scoped RealInnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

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
    (hy : ∀ i, AEStronglyMeasurable (fun σ ↦ ⟪b i, g σ⟫) (volume.restrict (Ici s₀)))
    (hyM : ∀ i, ∀ σ ∈ Ici s₀, ‖⟪b i, g σ⟫‖ ≤ M)
    (hwCont : ∀ i, Continuous (w i)) (hw : ∀ i, ∀ σ ≤ s, |w i σ| ≤ Real.exp (-γ * (s - σ)))
    (hw'Cont : ∀ i, Continuous (w' i)) (hw' : ∀ i σ, s ≤ σ → |w' i σ| ≤ Real.exp (-c * (σ - s)))
    (hmode : ∀ i, ⟪b i, u s⟫ = w i s₀ * ⟪b i, u s₀⟫ +
      (∫ σ in s₀..s, w i σ * ⟪b i, g σ⟫) - ∫ σ in Ioi s, w' i σ * ⟪b i, g σ⟫) (T : Finset ι) :
    ∑ i ∈ T, ⟪b i, u s⟫ ^ 2 ≤ √(∑ i ∈ T, ⟪b i, u s⟫ ^ 2) *
      (Real.exp (-γ * (s - s₀)) * ‖u s₀‖ + (∫ σ in s₀..s, Real.exp (-γ * (s - σ)) * ‖g σ‖) +
        ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖) := by
  set N := √(∑ i ∈ T, ⟪b i, u s⟫ ^ 2)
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
    (fun i ↦ ⟪b i, u s⟫) (fun i ↦ w i s₀) (fun i _ ↦ hw i s₀ hs) (u s₀))
  have h2 : (∫ σ in s₀..s, ∑ i ∈ T, ⟪b i, u s⟫ * (w i σ * ⟪b i, g σ⟫)) ≤
      N * ∫ σ in s₀..s, Real.exp (-γ * (s - σ)) * ‖g σ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le hs
      (ae_of_all _ fun σ hσ ↦ ?_) (((intervalIntegrable_of_norm_le hs hgm.norm
        (by simpa using hgM)).continuousOn_mul (by fun_prop)).const_mul N))
    rw [Real.norm_eq_abs]
    exact b.orthonormal.abs_sum_mul_mul_inner_le T _ _ (fun i _ ↦ hw i σ hσ.2) _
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
    exact b.orthonormal.abs_sum_mul_mul_inner_le T _ _ (fun i _ ↦ hw' i σ (le_of_lt hσ)) _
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
    fun i ↦ aestronglyMeasurable_const.inner hgm
  have hyM : ∀ i, ∀ σ ∈ Ici s₀, ‖⟪b i, g σ⟫‖ ≤ Mg :=
    fun i σ hσ ↦ (b.orthonormal.norm_inner_le_norm i _).trans (hMg σ hσ)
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
    · have := SymplecticGeometry.eq_exp_mul_add_integral_of_hasDerivWithinAt hs
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
          (intervalIntegrable_of_norm_le hs (hy i) (hyM i)))
        fun σ hσ ↦ (hderiv i σ hσ.1).mono Icc_subset_Ici_self
      simp [w, w', h, this]
    · have hl : lam i < 0 := ((hgap i).resolve_right h).trans_lt (neg_neg_of_pos hc)
      have hint := integrableOn_Ioi_mul hc hs (hw'Cont i) (hw' i) (hy i) (hyM i)
      simp only [w', h, ite_false] at hint
      have := SymplecticGeometry.eq_neg_integral_Ioi_of_hasDerivWithinAt hl
        (fun σ hσ ↦ (hderiv i σ (hs.trans hσ)).mono (Ici_subset_Ici.2 hs))
        ⟨Mu, fun σ hσ ↦ (b.orthonormal.norm_inner_le_norm i _).trans (hMu σ (hs.trans hσ))⟩ hint
      simp only [w, w', h, ite_false, zero_mul, smul_eq_mul] at this ⊢
      rw [this]
      simp
  have hR0 : 0 ≤ Real.exp (-(μ + c) * (s - s₀)) * ‖u s₀‖ +
      (∫ σ in s₀..s, Real.exp (-(μ + c) * (s - σ)) * ‖g σ‖) +
      ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖ :=
    add_nonneg (add_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hs fun σ _ ↦ by positivity))
      (setIntegral_nonneg measurableSet_Ioi fun σ _ ↦ by positivity)
  -- Every finite partial sum `S` of the squares of the coefficients satisfies `S ≤ √S * R`, so
  -- `S ≤ R ^ 2`, and Parseval concludes.
  refine b.norm_le_of_sum_norm_inner_sq_le hR0 fun T ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  have hle := b.sum_sq_inner_le hc hs hgm hMg hy hyM hwCont hw hw'Cont hw' hmode T
  set N := √(∑ i ∈ T, ⟪b i, u s⟫ ^ 2)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hle ⊢
  exact pow_le_pow_left₀ hN (by nlinarith) 2

/-- **Exponential decay of a solution of a diagonal system with a spectral gap.** Let `b` be a
Hilbert basis of a real Hilbert space, and let `u` and `g` be curves with
`⟪b i, u⟫' = -λ_i ⟪b i, u⟫ + ⟪b i, g⟫` on `[s₀, ∞)` for every `i`, where no `λ_i` lies in the
open interval `(-c, μ + c)`, with `c > 0`. Let `u` be bounded and `g` a.e.-strongly
measurable on `[s₀, ∞)`, and let `‖g s‖ ≤ ε s * ‖u s‖ + C * e^{-ν s}` for `s` large, where
`ε → 0` at `+∞` and `μ ≤ ν`. Then `‖u s‖ ≤ C' * e^{-μ s}` for some `C'` and every `s ≥ s₀`. -/
theorem exists_norm_le_mul_exp_of_hasDerivWithinAt_inner (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    {μ c ν C s₀ : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i ≤ -c ∨ μ + c ≤ lam i) (hμν : μ ≤ ν)
    {u g : ℝ → H} (hu : ∃ M, ∀ s ∈ Ici s₀, ‖u s‖ ≤ M)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ici s₀)))
    (hderiv : ∀ i, ∀ s ∈ Ici s₀, HasDerivWithinAt (fun s ↦ ⟪b i, u s⟫)
      (-lam i * ⟪b i, u s⟫ + ⟪b i, g s⟫) (Ici s₀) s)
    {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ᶠ s in atTop, ‖g s‖ ≤ ε s * ‖u s‖ + C * Real.exp (-ν * s)) :
    ∃ C', ∀ s ≥ s₀, ‖u s‖ ≤ C' * Real.exp (-μ * s) := by
  obtain ⟨M, hM⟩ := hu
  -- For `μ < 0` the bound is the boundedness of `u`, since then `e^{-μ s} ≥ e^{-μ s₀}`.
  rcases lt_or_ge μ 0 with hμ | hμ
  · refine ⟨max M 0 * Real.exp (μ * s₀), fun s hs ↦ (hM s hs).trans ((le_max_left M 0).trans ?_)⟩
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by nlinarith [hs.le]))
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 ((hε.eventually_le_const one_pos).and hg)
  set s₁ := max s₀ s₂
  have hsub : Ici s₁ ⊆ Ici s₀ := Ici_subset_Ici.2 (le_max_left _ _)
  have hle : ∀ σ ≥ s₁, ε σ ≤ 1 ∧ ‖g σ‖ ≤ ε σ * ‖u σ‖ + C * Real.exp (-ν * σ) :=
    fun σ hσ ↦ hs₂ σ ((le_max_right _ _).trans hσ)
  -- Past `s₁` the right-hand side is bounded, so variation of constants applies from `s₁`.
  have hgB : ∃ M', ∀ σ ∈ Ici s₁, ‖g σ‖ ≤ M' := by
    refine ⟨M + |C| * Real.exp (-ν * s₁), fun σ hσ ↦ (hle σ hσ).2.trans ?_⟩
    have h1 : ε σ * ‖u σ‖ ≤ M :=
      (mul_le_of_le_one_left (norm_nonneg _) (hle σ hσ).1).trans (hM σ (hsub hσ))
    have h2 : C * Real.exp (-ν * σ) ≤ |C| * Real.exp (-ν * s₁) :=
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [mem_Ici.1 hσ]))
        (Real.exp_pos _).le (abs_nonneg C)
    linarith
  have hvar : ∀ s ≥ s₁, ‖u s‖ ≤ ‖u s₁‖ * Real.exp (-(μ + c) * (s - s₁)) +
      (∫ σ in s₁..s, Real.exp (-(μ + c) * (s - σ)) * ‖g σ‖) +
      ∫ σ in Ioi s, Real.exp (-c * (σ - s)) * ‖g σ‖ := fun s hs ↦ by
    rw [mul_comm ‖u s₁‖]
    exact b.norm_le_of_hasDerivWithinAt_inner hc hgap ⟨M, fun σ hσ ↦ hM σ (hsub hσ)⟩
      (hgm.mono_set hsub) hgB (fun i σ hσ ↦ (hderiv i σ (hsub hσ)).mono hsub) hs
  obtain ⟨C₁, hC₁⟩ := SymplecticGeometry.exists_le_mul_exp_neg_of_le_integral_exp_kernel
    (f := fun s ↦ ‖u s‖) (h := fun s ↦ ‖g s‖) (K := ‖u s₁‖) (lt_add_of_pos_right μ hc) hc hμν
    (fun s _ ↦ norm_nonneg _) ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s (hsub hs)⟩
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hle s hs).1⟩ hε (fun σ hσ ↦ (hle σ hσ).2) hvar
  -- Before `s₁`, the bound is the boundedness of `u`.
  refine ⟨max C₁ (max M 0 * Real.exp (μ * s₁)), fun s hs ↦ ?_⟩
  rcases le_or_gt s₁ s with h | h
  · exact (hC₁ s h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine (hM s hs).trans ((le_max_left M 0).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by nlinarith))

end HilbertBasis

end
