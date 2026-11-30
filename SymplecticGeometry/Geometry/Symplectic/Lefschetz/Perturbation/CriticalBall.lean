/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Inv

/-!
# `∂̄ < ∂` on the ball of the correction at a critical point

Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic sequences that is uniformly
transverse in the sense of `∂` of the pencil quotient. At a centre `y` where `∂` of the pencil
quotient vanishes, `SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection` changes
`s¹` on a ball of radius `r` around `y`, so that the reading of the pencil quotient is the
quadratic model `quotientModel` on the ball of radius `r / 2`. This file shows that the
corrected pencil quotient `f` still has `‖∂̄f‖ < ‖∂f‖` on the ball of radius `r`, off its
centre, for `r` small, `c` small against `r ^ 2` and `k` large.

## Main results

* `norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: for a uniformly transverse pair, there are
  `R > 0` and `c₀ > 0` such that for `0 < r ≤ R`, then `k` large, at a centre `y` with
  `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, and for
  `‖c‖ ≤ c₀ * r ^ 2`, the pencil quotient of the corrected pair has `‖∂̄f‖ < ‖∂f‖` at every
  point `(D.chart k y).symm z` with `0 < ‖z‖ < r`. In the chart, write `q'` for the reading of
  that quotient and `e` for the norm of the derivative at `z` of `q' - quotientModel k y s c`.
  The flat `∂` and `∂̄` of `q'` for the pushed-forward structure are those of the model up to
  `2 * e` (`SymplecticGeometry.norm_flatDelWith_le`, `SymplecticGeometry.norm_flatDbarWith_le`).
  For `‖z‖ < r / 2` the quotient is the model, so `e = 0`, and the bounds on `∂` and `∂̄` of
  the model
  (`IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_flatDelWith_quotientModel`,
  `IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le`) give
  `2 * ‖∂̄‖ < ‖∂‖` once `k` is large. For `r / 2 ≤ ‖z‖ < r`, the bound
  `e ≤ C * (k ^ (-1/2) + r ^ 2 + ‖c‖ / r)` of
  `exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le` is
  below `η' * ‖z‖ / 24` once `r` and `c₀` are small and `k` is large. The factor `2` leaves
  room for the distortion of lengths by the chart
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFunction_chart_symm_lt_norm_delFunction`).
* `norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall_swap`, in the same namespace: the
  same statement where the second component dominates, for the swapped pair.
* `norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall`, in the same namespace:
  at a centre where the first component dominates, the comparison for the quotient of the swap
  of the corrected pair.
* `norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall_swap`, in the same
  namespace: the same at a centre where the second component dominates, for the correction of
  the swapped pair.

The last two results give the comparison for the pencil quotient of the swapped corrected pair
`fun x ↦ (s' x).swap`, which is `f⁻¹`, at the points of the ball where the second component of
`s'` does not vanish. On the ball the first component of `s'` is that of `s k`, whose norm stays
at least `η / 4` for a small radius
(`IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`,
`RescaledUnitaryCharts.norm_reading`), so `f` does not vanish there. Then `pencilQuotient_swap`
and `SmoothAlmostComplexStructure.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff`
carry the comparison from `f` to `f⁻¹`, as in `RegularPoint.lean`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **`∂̄ < ∂` on the critical ball after the correction.** Let `M` be a Hausdorff boundaryless
manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form,
`ρ₀ > 0`, and let the pair `s = (s⁰, s¹)` of asymptotically holomorphic sequences be uniformly
transverse in the sense of `∂` of the pencil quotient with constants `η > 0` and `η' > 0`. There
are `R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point
`y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ < r`, the pencil quotient `f` of the
pair `(s⁰, s¹ - D.criticalPointCorrection k y r c (s k))` satisfies `‖∂̄f‖ < ‖∂f‖` at
`(D.chart k y).symm z`, for the structure `J`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ Metric.ball (0 : StdSpace ι) r, z ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x))
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x))
            ((D.chart k y).symm z)‖ := by
  obtain ⟨R₁, hR₁, C₁, hC₁⟩ :=
    hs₀.exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le
      D hg hJ hα hρ₀ hη hs₁
  obtain ⟨Cd, hCd⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le D hg hJ hα hρ₀ hη hs₀ hs₁
  obtain ⟨R₀, hR₀, hlow⟩ := IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading
    D hg hJ hα hρ₀ (half_pos hη) hs₀
  set C := max C₁ 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c₀ := η' / (192 * C)
  have hc₀ : 0 < c₀ := by positivity
  set R := min (min 1 R₀) (min R₁ c₀)
  refine ⟨R, lt_min (lt_min one_pos hR₀) (lt_min hR₁ hc₀), c₀, hc₀, fun r hr hrR ↦ ?_⟩
  obtain ⟨⟨hr1, hrR₀⟩, hrR₁, hrc₀⟩ : (r ≤ 1 ∧ r ≤ R₀) ∧ r ≤ R₁ ∧ r ≤ c₀ :=
    ⟨le_min_iff.1 (hrR.trans (min_le_left _ _)),
      le_min_iff.1 (hrR.trans (min_le_right _ _))⟩
  set Bm := max (D.bound 1) 0
  filter_upwards [hC₁, hCd, hlow,
    IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_flatDelWith_quotientModel
      D hg hρ₀ hη hη' hs₀ hs₁ ht,
    Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt Bm (by norm_num : (0 : ℝ) < 1 / 2),
    Real.eventually_mul_rpow_neg_half_lt (2 * max Cd 0) (by positivity : 0 < η' / 4),
    Real.eventually_mul_rpow_neg_half_lt (6 * C) (by positivity : 0 < η' * r / 32)]
    with k hC₁k hCdk hlowk hdelk hk hkρ hBk hCdκ hCκ y hy hy₁ hdel c hc z hz hz0
  set s' : Π x, PowerBundle P k x × PowerBundle P k x :=
    fun x ↦ ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)
  set q' := D.quotientReading k y s'
  set m := D.quotientModel k y (s k) c
  set J' := J.chartPushforward (D.chart k y).toOpenPartialHomeomorph
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hzr : ‖z‖ < r := mem_ball_zero_iff.1 hz
  have hz1 : ‖z‖ ≤ 1 := hzr.le.trans hr1
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzk : z ∈ Metric.ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (hz1.trans_lt hkρ)
  -- The error `e` of the derivative of `q'` against the model.
  obtain ⟨hq'd, he⟩ := hC₁k y (by linarith) hy₁ hdel r c hr hrR₁ z hzr
  set e := ‖fderiv ℝ (q' - m) z‖
  have hmd : DifferentiableAt ℝ m z :=
    (D.contDiff_quotientModel (n := 1) k y (s k) c).differentiable one_ne_zero z
  have hdd : DifferentiableAt ℝ (q' - m) z := hq'd.sub hmd
  -- On the ball of radius `r / 2`, `q'` is the model, so `e` vanishes there.
  have hin : ‖z‖ < r / 2 → e = 0 := fun hz2 ↦ by
    have hne : ∀ w ∈ Metric.closedBall (0 : StdSpace ι) (r / 2),
        D.reading k y (fun x ↦ (s k x).1) w ≠ 0 := fun w hw ↦ norm_pos_iff.1
      ((by positivity : 0 < η / 2 / 2).trans_le (hlowk y (by linarith) w
        (Metric.closedBall_subset_ball (by linarith) hw)))
    have hEq := D.quotientReading_sub_criticalPointCorrection_eqOn hk y
      (by linarith : r / 2 < ρ₀ * √k) c hne
    have hev : q' - m =ᶠ[nhds z] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz2))
        fun w hw ↦ sub_eq_zero.2 (hEq (Metric.ball_subset_closedBall hw))
    simp only [e, hev.fderiv_eq, fderiv_const_apply, norm_zero]
  -- The structure read in the chart is close to `J₀`.
  have hJ' : ‖J' z - stdComplexStructureCLM ι‖ ≤ 2 := by
    exact (D.norm_chartPushforward_sub_le_of_norm_le_one hk y hzk hz1).trans
      (by linarith [hBk] : Bm * κ ≤ 2)
  have hfac : 1 + 2⁻¹ * ‖J' z - stdComplexStructureCLM ι‖ ≤ 2 := by linarith
  have he0 : 0 ≤ e := norm_nonneg _
  -- `∂` and `∂̄` of `q'` against those of the model.
  have hdec : q' = (q' - m) + m := (sub_add_cancel q' m).symm
  have hdbar : ‖flatDbarWith J' q' z‖ ≤ ‖flatDbarWith J' m z‖ + 2 * e := by
    rw [hdec, flatDbarWith_add hdd hmd]
    refine (norm_add_le _ _).trans ?_
    have := (norm_flatDbarWith_le J' (q' - m) z).trans (mul_le_mul_of_nonneg_left hfac he0)
    linarith
  have hdel' : ‖flatDelWith J' m z‖ - 2 * e ≤ ‖flatDelWith J' q' z‖ := by
    rw [hdec, flatDelWith_add hdd hmd]
    have := (norm_flatDelWith_le J' (q' - m) z).trans (mul_le_mul_of_nonneg_left hfac he0)
    have := norm_sub_norm_le (flatDelWith J' m z) (-flatDelWith J' (q' - m) z)
    rw [sub_neg_eq_add, norm_neg, add_comm] at this
    linarith
  have hm₁ := hCdk y (by linarith) hy₁ c z hz1
  have hm₂ := hdelk y hy hy₁ hdel c z hz1
  -- The comparison of the flat operators, with room for the distortion of the chart.
  have hkey : 2 * ‖flatDbarWith J' q' z‖ < ‖flatDelWith J' q' z‖ := by
    have hCdz : 2 * (Cd * κ * ‖z‖) < η' / 4 * ‖z‖ := by
      have h1 : Cd * κ * ‖z‖ ≤ max Cd 0 * κ * ‖z‖ := by gcongr; exact le_max_left _ _
      nlinarith [hκ]
    rcases lt_or_ge ‖z‖ (r / 2) with hz2 | hz2
    · have := hin hz2
      nlinarith [hκ]
    · have hc' : ‖c‖ / r ≤ c₀ * r := by
        rw [div_le_iff₀ hr]
        linarith
      have he' : e ≤ C * (κ + r ^ 2 + c₀ * r) := he.trans (by
        gcongr
        exact le_max_left _ _)
      have h6 : 6 * e < η' / 4 * ‖z‖ := by
        have hCc : C * c₀ = η' / 192 := by
          simp only [c₀]
          field_simp
        have hr2 : C * r ^ 2 ≤ C * (c₀ * r) := by
          rw [sq]
          gcongr
        nlinarith [hκ]
      nlinarith [hκ]
  -- The transfer from the chart to `M`.
  have hread : (fun w ↦ pencilQuotient k s' ((D.chart k y).symm w)) = q' :=
    funext fun w ↦ (D.quotientReading_eq_pencilQuotient k y s' w).symm
  set t := Bm * ‖z‖ / √k
  have htκ : t ≤ Bm * κ := by
    have hBm : 0 ≤ Bm := le_max_right _ _
    calc t = Bm * ‖z‖ * κ := by simp only [t, κ, div_eq_mul_inv, Real.inv_sqrt_eq_rpow]
      _ ≤ Bm * 1 * κ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hBm) hκ
      _ = Bm * κ := by ring
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 / 2 := htκ.trans_lt hBk
  refine D.norm_dbarFunction_chart_symm_lt_norm_delFunction hg hk y hzk (by linarith [ht1]) ?_
  rw [hread]
  have hsq : √((1 + t) / (1 - t)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
    linarith [ht0, ht1]
  calc _ ≤ 2 * ‖flatDbarWith J' q' z‖ := by gcongr
    _ < _ := hkey

/-- **`∂̄ < ∂` on the critical ball after the correction, where the second component
dominates.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`,
there are `R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every
point `y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).2‖` where `∂` of the pencil quotient of the swapped
pair vanishes, for every `c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ < r`, the
pencil quotient `f` of the pair `(s¹, s⁰ - D.criticalPointCorrection k y r c s')`, for
`s' = fun x ↦ (s k x).swap`, satisfies `‖∂̄f‖ < ‖∂f‖` at `(D.chart k y).symm z`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall_swap
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      J.delFunction (pencilQuotient k fun x ↦ (s k x).swap) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ Metric.ball (0 : StdSpace ι) r, z ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x))
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x))
            ((D.chart k y).symm z)‖ := by
  simpa only [Prod.norm_swap, Prod.fst_swap, Prod.snd_swap] using
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall hg hJ hα hρ₀ hη hη' hs₁ hs₀
      (D.isUniformlyTransverseQuotientDel_swap.2 ht) (s := fun k y ↦ (s k y).swap)

/-- **`∂̄ < ∂` on the critical ball after the correction, for the quotient of the swapped
pair.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`, there are
`R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point `y`
with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ < r`, write `w` for
`(D.chart k y).symm z` and `s'` for the corrected pair
`(s⁰, s¹ - D.criticalPointCorrection k y r c (s k))`. If `(s' w).2 ≠ 0`, the pencil quotient
`f` of `fun x ↦ (s' x).swap` satisfies `‖∂̄f‖ < ‖∂f‖` at `w`, for the structure `J`. -/
theorem norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ Metric.ball (0 : StdSpace ι) r, z ≠ 0 →
        (s k ((D.chart k y).symm z)).2 -
            D.criticalPointCorrection k y r c (s k) ((D.chart k y).symm z) ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x).swap)
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x).swap)
            ((D.chart k y).symm z)‖ := by
  obtain ⟨R₁, hR₁, c₀, hc₀, hball⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht
  obtain ⟨R₀, hR₀, hlow⟩ := IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading
    D hg hJ hα hρ₀ (half_pos hη) hs₀
  refine ⟨min R₀ R₁, lt_min hR₀ hR₁, c₀, hc₀, fun r hr hrR ↦ ?_⟩
  filter_upwards [hball r hr (hrR.trans (min_le_right _ _)), hlow]
    with k hk hlowk y hy hy₁ hdel c hc z hz hz0 h₁
  -- The first component, which the correction leaves alone, does not vanish on the ball.
  have h₀ : (s k ((D.chart k y).symm z)).1 ≠ 0 := by
    have h := hlowk y (by linarith) z
      (Metric.ball_subset_ball (hrR.trans (min_le_left _ _)) hz)
    rw [norm_reading] at h
    exact norm_pos_iff.1 ((by positivity : (0 : ℝ) < η / 2 / 2).trans_le h)
  set s' : Π x, PowerBundle P k x × PowerBundle P k x :=
    fun x ↦ ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)
  rw [funext (pencilQuotient_swap (s := s')),
    J.norm_dbarFunction_fun_inv_lt_norm_delFunction_fun_inv_iff
      (pencilQuotient_ne_zero (s := s') h₀ h₁)]
  exact hk y hy hy₁ hdel c hc z hz hz0

/-- **`∂̄ < ∂` on the critical ball after the correction, where the second component dominates,
for the quotient of the swapped corrected pair.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall`, there are
`R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point `y`
with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).2‖` where `∂` of the pencil quotient of the swapped pair
vanishes, for every `c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ < r`, write `w`
for `(D.chart k y).symm z` and `s'` for the corrected pair
`(s¹, s⁰ - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap))`. If `(s' w).2 ≠ 0`, the
pencil quotient `f` of `fun x ↦ (s' x).swap`, whose first component is `s⁰` corrected, satisfies
`‖∂̄f‖ < ‖∂f‖` at `w`, for the structure `J`. -/
theorem norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall_swap
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : D.IsUniformlyTransverseQuotientDel η η' s) :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      J.delFunction (pencilQuotient k fun x ↦ (s k x).swap) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ Metric.ball (0 : StdSpace ι) r, z ≠ 0 →
        (s k ((D.chart k y).symm z)).1 -
            D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) ((D.chart k y).symm z) ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x).swap)
            ((D.chart k y).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun x ↦
            ((s k x).2, (s k x).1 -
              D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x).swap)
            ((D.chart k y).symm z)‖ := by
  simpa only [Prod.norm_swap, Prod.fst_swap, Prod.snd_swap] using
    D.norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall hg hJ hα hρ₀ hη hη'
      hs₁ hs₀ (D.isUniformlyTransverseQuotientDel_swap.2 ht) (s := fun k y ↦ (s k y).swap)

end RescaledUnitaryCharts

end SymplecticGeometry

end
