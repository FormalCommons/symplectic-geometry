/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar

/-!
# Changing the order of the pair in the transversality quantity of `∂` of the quotient

Swapping the two components of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` inverts
the reading of its pencil quotient in every chart
(`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_swap`). Since
`∂(1 / f) = -f⁻² ∂f` (`SymplecticGeometry.flatDelWith_inv`), the reading of `∂` of the quotient of
the swapped pair is that of `s` times `-g ^ 2`, where `g` is the reading of the quotient of the
swapped pair, at every point where the readings of both components are differentiable and
nonzero (`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_swap`). Its derivative
follows by the product rule
(`SymplecticGeometry.RescaledUnitaryCharts.hasFDerivAt_quotientDelReading_swap`).

## Main result

* `SymplecticGeometry.RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_swap`: for
  `c > 0` and `B` there is `C ≥ 1` such that, where both components of `s` have norm at least `c`
  at `y` and the readings of both in the chart centred at `y` are `C²` at `0` with `1`-jet norms
  at most `B`, a lower bound `θ` on the transversality quantity of `∂` of the quotient of `s` at
  `y` gives the lower bound `θ / C` on that of the swapped pair.

The derivative at `0` of the reading `-g ^ 2 • u` of `∂` of the swapped quotient is
`-g(0) ^ 2 • du_0` plus a term bounded by a constant times `‖u 0‖`. So either `‖u 0‖` is not
small compared with `θ`, and then neither is the value of the swapped reading, since `|g(0)|` is
bounded below; or it is, and the complex-linear part of `du_0`, bounded below by `θ`, passes its
bound to the swapped reading up to that error. This is the comparison of `s¹ / s⁰` with
`s⁰ / s¹` behind the symmetry of Donaldson's transversality condition for the derivative of the
pencil map in the two affine charts of `ℂP¹` [Donaldson1999] (see also [Auroux1997]).

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti ContinuousLinearMap
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- Swapping the two components of the pair inverts the reading of the pencil quotient, as it
inverts the quotient itself (`SymplecticGeometry.pencilQuotient_swap`). -/
@[simp]
theorem quotientReading_swap (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (z : StdSpace ι) :
    D.quotientReading k x (fun y ↦ (s y).swap) z = (D.quotientReading k x s z)⁻¹ := by
  simp only [quotientReading_def, Prod.fst_swap, Prod.snd_swap, inv_div]

/-- **The reading of `∂` of the quotient of the swapped pair.** At a point `z` where the readings
of both components of the pair are differentiable and nonzero, the reading of `∂` of the pencil
quotient of the swapped pair is `-g ^ 2` times that of the pair, where `g` is the reading at `z`
of the quotient of the swapped pair: `∂(1 / f) = -f⁻² ∂f`. -/
theorem quotientDelReading_swap [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (h₁ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).1)) z)
    (h₂ : DifferentiableAt ℝ (D.reading k x (fun y ↦ (s y).2)) z)
    (hne₁ : D.reading k x (fun y ↦ (s y).1) z ≠ 0)
    (hne₂ : D.reading k x (fun y ↦ (s y).2) z ≠ 0) :
    D.quotientDelReading k x (fun y ↦ (s y).swap) z =
      -(D.quotientReading k x (fun y ↦ (s y).swap) z ^ 2) • D.quotientDelReading k x s z := by
  have hq : D.quotientReading k x (fun y ↦ (s y).swap) = fun w ↦ (D.quotientReading k x s w)⁻¹ :=
    funext (D.quotientReading_swap k x s)
  have hne : D.quotientReading k x s z ≠ 0 := by
    rw [quotientReading_def]; exact div_ne_zero hne₂ hne₁
  rw [quotientDelReading_def, quotientDelReading_def, hq,
    flatDelWith_inv (D.differentiableAt_quotientReading h₁ h₂ hne₁) hne]
  ext i
  simp

/-- **The derivative of the reading of `∂` of the quotient of the swapped pair.** On a boundaryless
manifold, at a point `z` of the target of the chart where the readings of both components of the
pair are `C²` and nonzero, the reading of `∂` of the quotient of the swapped pair has derivative
`-g ^ 2 • du + (-2 g dg) ⊗ u` at `z`, where `u` is the reading of `∂` of the quotient of the pair
and `g` the reading of the quotient of the swapped pair. -/
theorem hasFDerivAt_quotientDelReading_swap [I.Boundaryless] [DecidableEq ι] {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target)
    (h₁ : ContDiffAt ℝ 2 (D.reading k x (fun y ↦ (s y).1)) z)
    (h₂ : ContDiffAt ℝ 2 (D.reading k x (fun y ↦ (s y).2)) z)
    (hne₁ : D.reading k x (fun y ↦ (s y).1) z ≠ 0)
    (hne₂ : D.reading k x (fun y ↦ (s y).2) z ≠ 0) :
    HasFDerivAt (D.quotientDelReading k x (fun y ↦ (s y).swap))
      (-(D.quotientReading k x (fun y ↦ (s y).swap) z ^ 2 •
          fderiv ℝ (D.quotientDelReading k x s) z) +
        (-((2 * D.quotientReading k x (fun y ↦ (s y).swap) z) •
          fderiv ℝ (D.quotientReading k x (fun y ↦ (s y).swap)) z)).smulRight
          (D.quotientDelReading k x s z)) z := by
  set g := D.quotientReading k x (fun y ↦ (s y).swap)
  have hu : DifferentiableAt ℝ (D.quotientDelReading k x s) z :=
    (D.contDiffAt_quotientDelReading (n := 1) hz (by exact_mod_cast h₁)
      (by exact_mod_cast h₂) hne₁).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g z :=
    (D.contDiffAt_quotientReading (s := fun y ↦ (s y).swap) h₂ h₁ hne₂).differentiableAt
      (by simp)
  -- Near `z`, the reading for the swapped pair is `-g ^ 2` times that for the pair.
  have hev : (fun w ↦ (-(g w ^ 2)) • D.quotientDelReading k x s w) =ᶠ[nhds z]
      D.quotientDelReading k x (fun y ↦ (s y).swap) := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp),
      h₁.continuousAt.eventually_ne hne₁, h₂.continuousAt.eventually_ne hne₂]
      with w hw₁ hw₂ hw₁' hw₂'
    exact (D.quotientDelReading_swap (hw₁.differentiableAt (by simp))
      (hw₂.differentiableAt (by simp)) hw₁' hw₂').symm
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev.symm
  refine (((hg.hasFDerivAt.pow 2).neg).fun_smul hu.hasFDerivAt).congr_fderiv ?_
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.neg_apply, neg_smul]

/-- **Swapping the pair in the transversality quantity of `∂` of the quotient.** On a boundaryless
manifold, for `c > 0` and `B` there is a constant `C ≥ 1`, independent of `k ≥ k₀`, of the point
`y` and of the pair `s`, with the following property. Let both components of `s` have norm at
least `c` at `y`, and let their readings in the chart centred at `y` be `C²` at `0` with `1`-jet
norms at most `B` there. Then every lower bound `θ` on the transversality quantity of `∂` of the
pencil quotient of `s` at `y` gives the lower bound `θ / C` on that of the swapped pair. -/
theorem le_quotientDelTransversalityQuantity_swap [I.Boundaryless] [DecidableEq ι] {c : ℝ}
    (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ (y : M) (s : Π y, PowerBundle P k y × PowerBundle P k y),
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).1) 0 →
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 →
      D.jetNorm k 1 (fun y ↦ (s y).1) y ≤ B → D.jetNorm k 1 (fun y ↦ (s y).2) y ≤ B →
      c ≤ ‖(s y).1‖ → c ≤ ‖(s y).2‖ → ∀ {θ : ℝ},
      θ ≤ D.quotientDelTransversalityQuantity k s y →
      θ / C ≤ D.quotientDelTransversalityQuantity k (fun y ↦ (s y).swap) y := by
  -- The constants: `b` bounds the readings, `K` the error term, and `a ≤ ‖g 0‖ ^ 2`.
  obtain ⟨Q, hQ⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 1 hc (max B c)
  set b := max B c
  have hb : 0 < b := lt_max_of_lt_right hc
  have hcb : c ≤ b := le_max_right _ _
  set K := 2 * (b / c) * max Q 0
  set a := (c / b) ^ 2
  set m := a / (2 * (K + 1))
  have hK : 0 ≤ K := by positivity
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hb).2 hcb)
  have hm0 : 0 < m := by positivity
  have hma : m ≤ a / 2 := div_le_div_of_nonneg_left ha0.le (by norm_num) (by linarith)
  have hKm : K * m ≤ a / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨(a * m)⁻¹, (one_le_inv₀ (by positivity)).2 (by nlinarith),
    fun {k} hk y s hs₁ hs₂ hB₁ hB₂ hc₁ hc₂ θ hθ ↦ ?_⟩
  rw [div_inv_eq_mul]
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · exact (mul_nonpos_of_nonpos_of_nonneg hθ0 (by positivity)).trans
      (D.quotientDelTransversalityQuantity_nonneg k _ y)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [D.quotientDelTransversalityQuantity_of_isEmpty] at hθ
    linarith
  rw [le_quotientDelTransversalityQuantity_iff] at hθ ⊢
  -- Bounds at `0` on the reading `g = r₁ / r₂` of the quotient of the swapped pair.
  simp only [jetNorm_def] at hB₁ hB₂
  set r₁ := D.reading k y fun y ↦ (s y).1
  set r₂ := D.reading k y fun y ↦ (s y).2
  set g := D.quotientReading k y fun y ↦ (s y).swap
  set u := D.quotientDelReading k y s
  set w := D.quotientDelReading k y fun y ↦ (s y).swap
  have hz := D.zero_mem_chart_target hk y
  have hn₁ : ‖r₁ 0‖ = ‖(s y).1‖ := by rw [norm_reading, D.chart_symm_zero hk y]
  have hn₂ : ‖r₂ 0‖ = ‖(s y).2‖ := by rw [norm_reading, D.chart_symm_zero hk y]
  have hne₁ : r₁ 0 ≠ 0 := norm_pos_iff.1 (by rw [hn₁]; linarith)
  have hne₂ : r₂ 0 ≠ 0 := norm_pos_iff.1 (by rw [hn₂]; linarith)
  have hb₁ : ‖r₁ 0‖ ≤ b := (norm_le_jetNormAt 1 r₁ 0).trans (hB₁.trans (le_max_left _ _))
  have hb₂ : ‖r₂ 0‖ ≤ b := (norm_le_jetNormAt 1 r₂ 0).trans (hB₂.trans (le_max_left _ _))
  have hgq : g = fun z ↦ r₁ z / r₂ z := funext fun z ↦ by
    simp only [g, quotientReading_def, Prod.fst_swap, Prod.snd_swap, r₁, r₂]
  have hg0 : ‖g 0‖ = ‖r₁ 0‖ / ‖r₂ 0‖ := by rw [hgq, norm_div]
  have hga : a ≤ ‖g 0‖ ^ 2 := by
    rw [hg0]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div₀ (norm_nonneg _) (hn₁ ▸ hc₁) (by linarith) hb₂) 2
  have hgb : ‖g 0‖ ≤ b / c := by
    rw [hg0]
    exact div_le_div₀ hb.le hb₁ hc (by linarith)
  have hdg : ‖fderiv ℝ g 0‖ ≤ max Q 0 := by
    refine (norm_fderiv_le_jetNormAt le_rfl g 0).trans (le_trans ?_ (le_max_left _ _))
    rw [hgq]
    exact hQ (hs₁.of_le (by norm_num)) (hs₂.of_le (by norm_num)) (hB₁.trans (le_max_left _ _))
      (hB₂.trans (le_max_left _ _)) (by linarith)
  -- The derivative at `0` of the reading for the swapped pair, and the size of its error term.
  have hw' := (D.hasFDerivAt_quotientDelReading_swap hz hs₁ hs₂ hne₁ hne₂).fderiv
  have hw0 : w 0 = -(g 0 ^ 2) • u 0 :=
    D.quotientDelReading_swap (hs₁.differentiableAt (by simp)) (hs₂.differentiableAt (by simp))
      hne₁ hne₂
  set h' := -((2 * g 0) • fderiv ℝ g 0)
  have hh' : ‖h'‖ ≤ K := by
    rw [norm_neg, norm_smul, norm_mul, Complex.norm_two, show K = 2 * (b / c * max Q 0) by ring,
      mul_assoc]
    gcongr
  -- Either `‖u 0‖` is small, and the bound passes to the complex-linear part, or it is not.
  intro hsmall v
  set J₀ := LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap
  have hA : complexLinearPartContinuousLinearMap J₀
      (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
      (fderiv ℝ w 0) v =
      -(g 0 ^ 2 • complexLinearPartContinuousLinearMap J₀
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ u 0) v) +
      complexLinearPartContinuousLinearMap J₀ (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) h' v • u 0 := by
    rw [hw']
    simp only [complexLinearPartContinuousLinearMap_apply_apply, TauCeti.complexLinearPart_apply,
      coe_coe, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply, add_apply, neg_apply,
      smul_apply, smulRight_apply, map_add, smul_eq_mul, Complex.real_smul]
    module
  have hgg : ‖-(g 0 ^ 2)‖ = ‖g 0‖ ^ 2 := by rw [norm_neg, norm_pow]
  have hu0 : ‖u 0‖ < θ * m := by
    rw [hw0, norm_smul, hgg] at hsmall
    have := norm_nonneg (u 0)
    nlinarith
  have hAu := hθ (hu0.trans_le (by nlinarith)) v
  have hE : ‖complexLinearPartContinuousLinearMap J₀ (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) h' v‖ ≤
      K * ‖v‖ :=
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((norm_complexLinearPartContinuousLinearMap_le
      (fun v ↦ (norm_stdComplexStructure v).le) (fun w ↦ by simp) _).trans hh')
      (norm_nonneg v))
  rw [hA]
  refine le_trans ?_ (norm_sub_norm_le _ (-(_ • u 0)) |>.trans_eq (by rw [sub_neg_eq_add]))
  rw [norm_neg, norm_neg, norm_smul, norm_smul, norm_pow]
  have hu := norm_nonneg (u 0)
  have h1 : a * (θ * ‖v‖) ≤ ‖g 0‖ ^ 2 * ‖complexLinearPartContinuousLinearMap J₀
      (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
      (fderiv ℝ u 0) v‖ := mul_le_mul hga hAu (by positivity) (by positivity)
  have h2 : ‖complexLinearPartContinuousLinearMap J₀ (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) h' v‖ *
      ‖u 0‖ ≤ K * ‖v‖ * (θ * m) := mul_le_mul hE hu0.le hu (by positivity)
  have h3 : θ * (a * m) * ‖v‖ + K * ‖v‖ * (θ * m) ≤ a * (θ * ‖v‖) := by
    have : (a * m + K * m) * (θ * ‖v‖) ≤ a * (θ * ‖v‖) := by
      gcongr
      nlinarith
    linarith
  linarith

end RescaledUnitaryCharts

end SymplecticGeometry
