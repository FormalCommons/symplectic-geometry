/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Model
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic

/-!
# The correction at a critical point of the pencil quotient

For rescaled unitary charts `D`, a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` and a
point `x`, this file defines the change `criticalPointCorrection` of the second component that
makes the reading `q = D.quotientReading k x s` of the pencil quotient equal, near the centre of
the chart at `x`, to the quadratic model `D.quotientModel k x s c` of
`SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Model`, and bounds
the correction and the corrected quotient on the ball about a critical point of the pencil
quotient.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection`: for a radius `r` and
  `c : ℂ`, the section extended by zero from `χ * (E - c) * f⁰` in the chart at `x`, for
  `χ = SymplecticGeometry.chartCutoff r`, `E = q - quotientModel k x s 0` and `f⁰` the
  reading of `s⁰`. It vanishes off the image of the ball of radius `r`
  (`SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection_apply_eq_zero`).
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_criticalPointCorrection`: where
  the readings of both components of `s` are `C^m` on the closed ball of radius `r` and that of
  `s⁰` does not vanish there, the reading of the correction in the chart at any point is `C^m` at
  the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_criticalPointCorrection_apply`:
  at a point `z` of the chart where `f⁰` does not vanish, subtracting the correction from
  `s¹` makes the reading of the pencil quotient `quotientModel k x s c z + (1 - χ z) * (E z - c)`,
  since the reading of the quotient loses `χ * (E - c)`
  (`SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_snd`).
* `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_sub_criticalPointCorrection_eqOn`:
  where `f⁰` does not vanish on the closed ball of radius `r / 2`, on which `χ = 1`, the reading
  of the pencil quotient of the corrected pair is `quotientModel k x s c` there.
* `exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le`, in the
  namespace `SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`: with the
  hypotheses of the error bound `exists_norm_quotientReading_sub_quotientModel_le`, in the same
  namespace, of
  `SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Model`, there
  are `0 < R ≤ 1` and `C ≥ 0` such that for `k` large, on the ball of radius `R` about a
  centre `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` at which `∂` of the pencil quotient
  vanishes, `E` is `C²`, `f⁰` does not vanish, and
  `‖Dⁱ (E - c) z‖ ≤ A * r ^ (2 - i)` for `i ≤ 2`, `‖z‖ ≤ r ≤ R` and
  `A = C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)`
  (`SymplecticGeometry.norm_iteratedFDeriv_sub_const_le_mul_pow`).
* `IsAsymptoticallyHolomorphic.exists_jetNorm_criticalPointCorrection_le`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`: with the same hypotheses, there are `R > 0` and
  `C` such that for `k` large, `0 < r ≤ R` and every `c`, the correction at a centre `y` as
  in the previous result has `2`-jet norm at most `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)`
  everywhere. On the closed ball of radius `r`, the previous result bounds `‖Dⁱ (E - c)‖` by
  `A * r ^ (2 - i)`, so by Tau Ceti's Leibniz bound
  `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_forall_le` the product with `f⁰`,
  whose `2`-jet is bounded, satisfies the same bounds up to a constant, and the bound on
  sections cut off at radius `r`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chartCutoff_mul_le`,
  with `n = 2`) gives the bound on the section.
* `exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le`, in
  the namespace `SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`: with the
  same hypotheses, there are `R > 0` and `C` such that for `k` large, `0 < r ≤ R`, every `c`
  and `‖z‖ < r`, the reading `q'` of the pencil quotient of the corrected pair is
  differentiable at `z` and
  `‖d(q' - quotientModel k y s c) z‖ ≤ C * (k ^ (-1/2) + r ^ 2 + ‖c‖ / r)`. Near `z`, where the
  reading of `s⁰` does not vanish, `q' - quotientModel k y s c` is `(1 - χ) • (E - c)`, so its
  derivative is at most `‖dχ‖ * ‖E - c‖ + ‖d(E - c)‖`, with `‖dχ‖ ≤ C / r`
  (`SymplecticGeometry.exists_norm_iteratedFDeriv_chartCutoff_le`) and the bounds on `E - c` of
  the setup on the critical ball above.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.10 and §7.4
-/

public section

open Bundle TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Matrix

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

/-! ### The correction and the corrected pencil quotient -/

/-- The **correction at a critical point** `x` of the pencil quotient of a pair
`s = (s⁰, s¹)`, at radius `r` and with shift `c : ℂ`: the section extended by zero from
`z ↦ χ z * ((E z - c) * f⁰ z)` in the chart at `x`, where `χ = chartCutoff r`, `f⁰` is the
reading of `s⁰` and `E = D.quotientReading k x s - D.quotientModel k x s 0` is the error of the
quadratic model. -/
noncomputable def criticalPointCorrection (k : ℕ) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) : Π y, PowerBundle P k y :=
  D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) *
    (((D.quotientReading k x s - D.quotientModel k x s 0) z - c) *
      D.reading k x (fun y ↦ (s y).1) z)

theorem criticalPointCorrection_def (k : ℕ) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) :
    D.criticalPointCorrection k x r c s = D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) *
      (((D.quotientReading k x s - D.quotientModel k x s 0) z - c) *
        D.reading k x (fun y ↦ (s y).1) z) :=
  (rfl)

/-- For `k₀ ≤ k` and `0 < r < ρ₀ * √k`, if the readings at `x` of both components of a pair `s`
are `C^m` on the closed ball of radius `r`, and that of the first does not vanish there, then
for every shift `c` the reading at every point `y` of the correction of `s` at the critical
point `x` is `C^m` at the centre. -/
theorem contDiffAt_reading_criticalPointCorrection [T2Space M] {m : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    (x : M) {r : ℝ} (hr : 0 < r) (hrk : r < ρ₀ * √k) (c : ℂ)
    {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (h₀ : ∀ w ∈ Metric.closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k x fun y ↦ (s y).1) w)
    (h₁ : ∀ w ∈ Metric.closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k x fun y ↦ (s y).2) w)
    (hne : ∀ w ∈ Metric.closedBall (0 : StdSpace ι) r, D.reading k x (fun y ↦ (s y).1) w ≠ 0)
    (y : M) :
    ContDiffAt ℝ m (D.reading k y (D.criticalPointCorrection k x r c s)) 0 := by
  rw [criticalPointCorrection_def]
  refine D.contDiffAt_reading_sectionOfReading_chartCutoff_mul hk x hr hrk (fun w hw ↦ ?_) y
  exact (((D.contDiffAt_quotientReading (h₀ w hw) (h₁ w hw) (hne w hw)).sub
    (D.contDiff_quotientModel k x s 0).contDiffAt).sub contDiffAt_const).mul (h₀ w hw)

/-- For `k₀ ≤ k` and `‖z‖ < ρ₀ * √k`, the reading at `x` of the correction at `x` is
`χ z * ((E z - c) * f⁰ z)`, for `χ = chartCutoff r`, `E` the error of the quadratic model and
`f⁰` the reading of the first component. -/
theorem reading_criticalPointCorrection {k : ℕ} (hk : k₀ ≤ k) (x : M) (r : ℝ) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < ρ₀ * √k) :
    D.reading k x (D.criticalPointCorrection k x r c s) z = (chartCutoff r z : ℂ) *
      (((D.quotientReading k x s - D.quotientModel k x s 0) z - c) *
        D.reading k x (fun y ↦ (s y).1) z) := by
  rw [criticalPointCorrection_def, D.reading_sectionOfReading hk x _ (mem_ball_zero_iff.2 hz)]

/-- For `r > 0`, the correction at `x` vanishes at the points that are not the image under
`(D.chart k x).symm` of a point of the open ball of radius `r`. -/
theorem criticalPointCorrection_apply_eq_zero {k : ℕ} {x : M} {r : ℝ} (hr : 0 < r) (c : ℂ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) {y : M}
    (hy : y ∉ (D.chart k x).symm '' Metric.ball 0 r) :
    D.criticalPointCorrection k x r c s y = 0 := by
  rw [criticalPointCorrection_def]
  exact D.sectionOfReading_chartCutoff_mul_apply_eq_zero hr _ hy

/-- **The pencil quotient after the correction at a critical point, pointwise.** For `k₀ ≤ k`
and `‖z‖ < ρ₀ * √k`, if the reading at `x` of the first component of `s` does not vanish at `z`,
then the reading at `z` of the pencil quotient of the pair
`(s⁰, s¹ - D.criticalPointCorrection k x r c s)` is
`D.quotientModel k x s c z + (1 - χ z) * (E z - c)`, for `χ = chartCutoff r` and
`E = D.quotientReading k x s - D.quotientModel k x s 0` the error of the quadratic model. -/
theorem quotientReading_sub_criticalPointCorrection_apply {k : ℕ} (hk : k₀ ≤ k) (x : M) (r : ℝ)
    (c : ℂ) (s : Π y, PowerBundle P k y × PowerBundle P k y) {z : StdSpace ι}
    (hz : ‖z‖ < ρ₀ * √k) (hs : D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    D.quotientReading k x (fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k x r c s y)) z =
      D.quotientModel k x s c z + (1 - (chartCutoff r z : ℂ)) *
        ((D.quotientReading k x s - D.quotientModel k x s 0) z - c) := by
  rw [quotientReading_sub_snd, D.reading_criticalPointCorrection hk x r c s hz, mul_div_assoc,
    mul_div_cancel_right₀ _ hs, Pi.sub_apply, quotientModel_def, quotientModel_def]
  ring

/-- **The pencil quotient after the correction at a critical point.** For `k₀ ≤ k` and
`r / 2 < ρ₀ * √k`, if the reading at `x` of the first component of `s` does not vanish on the
closed ball of radius `r / 2`, then on that ball the reading at `x` of the pencil quotient of the
pair `(s⁰, s¹ - D.criticalPointCorrection k x r c s)` is the quadratic model
`D.quotientModel k x s c`. Applied to the swapped pair `fun y ↦ (s y).swap`, it gives the same
where the second component does not vanish. -/
theorem quotientReading_sub_criticalPointCorrection_eqOn {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ}
    (hrk : r / 2 < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) (r / 2),
      D.reading k x (fun y ↦ (s y).1) z ≠ 0) :
    Set.EqOn
      (D.quotientReading k x fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k x r c s y))
      (D.quotientModel k x s c) (Metric.closedBall 0 (r / 2)) := by
  intro z hz
  rw [D.quotientReading_sub_criticalPointCorrection_apply hk x r c s
      (mem_ball_zero_iff.1 (Metric.closedBall_subset_ball hrk hz)) (hs z hz),
    chartCutoff_eqOn_closedBall r hz, Pi.one_apply, Complex.ofReal_one, sub_self, zero_mul,
    add_zero]

/-! ### Bounds on the critical ball -/

namespace IsAsymptoticallyHolomorphic

/-- **The error of the quadratic model on the critical ball.** Let `M` be a Hausdorff
boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and
`η > 0`. There are `0 < R ≤ 1` and `C ≥ 0` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, at every `z` of the
ball of radius `R` the error `E = D.quotientReading k y (s k) - D.quotientModel k y (s k) 0` is
`C²`, the reading of `s⁰` does not vanish, and for every `c : ℂ`, every `r ≤ R` with
`0 < r` and `‖z‖ ≤ r`, and every `i ≤ 2`, the `i`-th derivative of `E - c` at `z` has norm at
most `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2) * r ^ (2 - i)`. Applied to the swapped pair
`fun k y ↦ (s k y).swap`, it gives the same where the second component dominates. -/
theorem exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, R ≤ 1 ∧ ∃ C ≥ 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ z ∈ Metric.ball (0 : StdSpace ι) R,
        ContDiffAt ℝ 2 (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z ∧
        D.reading k y (fun y ↦ (s k y).1) z ≠ 0 ∧
        ∀ (r : ℝ) (c : ℂ), 0 < r → ‖z‖ ≤ r → r ≤ R → ∀ i ≤ 2,
          ‖iteratedFDeriv ℝ i
              (fun w ↦ (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) w - c) z‖ ≤
            C * (r + (k : ℝ) ^ (-1 / 2 : ℝ) / r + ‖c‖ / r ^ 2) * r ^ (2 - i) := by
  obtain ⟨R₁, hR₁, C₁, hC₁⟩ :=
    IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  obtain ⟨R₀, hR₀, B, -, hB⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_jetNormAt_reading_le_and_half_le_norm D hg hJ
      hα hρ₀ (by positivity : 0 < η / 4) hs₀ hs₁ 2
  set C := max C₁ 0
  have hC : 0 ≤ C := le_max_right _ _
  set R := min 1 (min R₀ R₁)
  obtain ⟨hR1, hRR₀, hRR₁⟩ : R ≤ 1 ∧ R ≤ R₀ ∧ R ≤ R₁ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨R, lt_min one_pos (lt_min hR₀ hR₁), hR1, C + 1, by positivity, ?_⟩
  filter_upwards [hC₁, hB] with k hCk hkB y hy hy₁ hdel z hz
  obtain ⟨hc₀, hc₁, -, -, hlz⟩ := hkB y (by linarith) z (Metric.ball_subset_ball hRR₀ hz)
  have hne : D.reading k y (fun y ↦ (s k y).1) z ≠ 0 :=
    norm_pos_iff.1 ((by positivity : 0 < η / 4 / 2).trans_le hlz)
  have hE : ContDiffAt ℝ 2 (D.quotientReading k y (s k) - D.quotientModel k y (s k) 0) z :=
    (D.contDiffAt_quotientReading (hc₀.of_le (by simp)) (hc₁.of_le (by simp)) hne).sub
      (D.contDiff_quotientModel k y (s k) 0).contDiffAt
  refine ⟨hE, hne, fun r c hr hzr hrR i hi ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hCk y hy hy₁ hdel z (Metric.ball_subset_ball hRR₁ hz)
  have hCC : C₁ ≤ C := le_max_left _ _
  exact norm_iteratedFDeriv_sub_const_le_mul_pow hr (hrR.trans hR1) hC
    (Real.rpow_nonneg (Nat.cast_nonneg k) _) hzr hE
    (h0.trans (mul_le_mul_of_nonneg_right hCC (by positivity)))
    (h1.trans (mul_le_mul_of_nonneg_right hCC (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))) c hi

/-- **The size of the correction at a critical point.** Let `M` be a Hausdorff boundaryless
manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form,
`ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and `η > 0`. There are
`R > 0` and `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`0 < r ≤ R` and every `c : ℂ`, the correction `D.criticalPointCorrection k y r c (s k)` has
`2`-jet norm at most `C * (r + k ^ (-1/2) / r + ‖c‖ / r ^ 2)` at every point. Applied to the
swapped pair `fun k y ↦ (s k y).swap`, it gives the same bound where the second component
dominates. -/
theorem exists_jetNorm_criticalPointCorrection_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ (r : ℝ) (c : ℂ), 0 < r → r ≤ R → ∀ x : M,
        D.jetNorm k 2 (D.criticalPointCorrection k y r c (s k)) x ≤
          C * (r + (k : ℝ) ^ (-1 / 2 : ℝ) / r + ‖c‖ / r ^ 2) := by
  obtain ⟨R, hR, hR1, C, hC, hE⟩ :=
    exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  obtain ⟨B₀, hB₀0, hB₀⟩ :=
    IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le D hg hJ hα hρ₀ hs₀ 1 2
  obtain ⟨C₂, -, hC₂⟩ := D.exists_jetNorm_sectionOfReading_chartCutoff_mul_le hg hJ hα hρ₀ 2
  refine ⟨R / 2, half_pos hR, C₂ * (4 * B₀ * C), ?_⟩
  filter_upwards [hE, hB₀, hC₂] with k hEk hk₀ hC₂k
  intro y hy hy₁ hdel r c hr hrR x
  set f := D.reading k y fun y ↦ (s k y).1
  set Er := D.quotientReading k y (s k) - D.quotientModel k y (s k) 0
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hrR' : r < R := hrR.trans_lt (half_lt_self hR)
  have hr1 : r < 1 := hrR'.trans_le hR1
  have hball : Metric.closedBall (0 : StdSpace ι) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hrR'
  -- On the closed ball of radius `r`, the error and `f` are `C²`, and `f` has `2`-jet norm at
  -- most `B₀`.
  have hpt : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ 2 Er z ∧ ContDiffAt ℝ 2 f z ∧ jetNormAt ℝ 2 f z ≤ B₀ := by
    intro z hz
    obtain ⟨hc₀, -, hj₀, -⟩ := hk₀ y z (Metric.closedBall_subset_ball hr1 hz)
    exact ⟨(hEk y hy hy₁ hdel z (hball hz)).1, hc₀.of_le (by simp), hj₀⟩
  -- The derivatives of `E - c` on that ball.
  set A := C * (r + κ / r + ‖c‖ / r ^ 2)
  have hh : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun w ↦ Er w - c) z‖ ≤ A * r ^ (2 - i) := fun z hz ↦
    (hEk y hy hy₁ hdel z (hball hz)).2.2 r c hr (mem_closedBall_zero_iff.1 hz) hrR'.le
  -- By the Leibniz rule, `(E - c) * f` has `j`-th derivative at most `4 * A * B₀ * r ^ (2 - j)`.
  have hprod : ∀ z ∈ Metric.closedBall (0 : StdSpace ι) r, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun w ↦ (Er w - c) * f w) z‖ ≤ 4 * A * B₀ * r ^ (2 - j) := by
    intro z hz j hj
    have hjn : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
    have h := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le
      (((hpt z hz).1.sub (contDiffAt_const (c := c))).of_le hjn) ((hpt z hz).2.1.of_le hjn)
      (M₁ := A * r ^ (2 - j)) (fun i hi ↦ (hh z hz i (hi.trans hj)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le (by omega))
          (by positivity)))
      (fun i hi ↦ (norm_iteratedFDeriv_le_jetNormAt (hi.trans hj) f z).trans (hpt z hz).2.2)
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hj
    simp only [ContinuousLinearMap.mul_apply'] at h
    calc _ ≤ 1 * 2 ^ 2 * (A * r ^ (2 - j)) * B₀ := h.trans (by gcongr; exact opNorm_mul_le _ _)
      _ = 4 * A * B₀ * r ^ (2 - j) := by ring
  rw [criticalPointCorrection_def]
  exact (hC₂k y (A := 4 * A * B₀) hr hr1.le (fun z hz ↦ ((hpt z hz).1.sub contDiffAt_const).mul
    (hpt z hz).2.1) hprod x).trans_eq (by simp only [A]; ring)

/-- **The corrected pencil quotient against the model on the critical ball.** Let `M` be a
Hausdorff boundaryless manifold with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form, `ρ₀ > 0`, `s = (s⁰, s¹)` a pair of asymptotically holomorphic sequences and
`η > 0`. There are `R > 0` and `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every
`0 < r ≤ R`, every `c : ℂ` and every `z` with `‖z‖ < r`, the reading `q'` at `y` of the pencil
quotient of the pair `(s⁰, s¹ - D.criticalPointCorrection k y r c (s k))` is differentiable at
`z`, and the derivative at `z` of `q' - D.quotientModel k y (s k) c` has norm at most
`C * (k ^ (-1/2) + r ^ 2 + ‖c‖ / r)`. Applied to the swapped pair `fun k y ↦ (s k y).swap`, it
gives the same where the second component dominates. -/
theorem exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le
    [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ R > 0, ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ (r : ℝ) (c : ℂ), 0 < r → r ≤ R → ∀ z : StdSpace ι, ‖z‖ < r →
        DifferentiableAt ℝ (D.quotientReading k y fun x ↦
          ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)) z ∧
        ‖fderiv ℝ ((D.quotientReading k y fun x ↦
            ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)) -
              D.quotientModel k y (s k) c) z‖ ≤
          C * ((k : ℝ) ^ (-1 / 2 : ℝ) + r ^ 2 + ‖c‖ / r) := by
  obtain ⟨R, hR, hR1, C, -, hE⟩ :=
    exists_norm_iteratedFDeriv_quotientReading_sub_quotientModel_sub_const_le D hg hJ hα hρ₀
      hη hs₀ hs₁
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_norm_iteratedFDeriv_chartCutoff_le (V := StdSpace ι) 1
  refine ⟨R, hR, (1 + Cχ) * C, ?_⟩
  filter_upwards [hE, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hEk hk hks
  intro y hy hy₁ hdel r c hr hrR z hz
  set q' := D.quotientReading k y fun x ↦
    ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x) with hq'
  set Er := D.quotientReading k y (s k) - D.quotientModel k y (s k) 0
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  set χ : StdSpace ι → ℝ := chartCutoff r
  -- On the ball of radius `R`, the error is `C²`, and `q'` minus the model is `(1 - χ) • (E - c)`.
  have hU : ∀ w ∈ Metric.ball (0 : StdSpace ι) R, ContDiffAt ℝ 2 Er w ∧
      q' w - D.quotientModel k y (s k) c w = (1 - χ w) • (Er w - c) := by
    intro w hw
    obtain ⟨hEw, hne, -⟩ := hEk y hy hy₁ hdel w hw
    have hwk : ‖w‖ < ρ₀ * √k := ((mem_ball_zero_iff.1 hw).trans_le hR1).trans hks
    refine ⟨hEw, ?_⟩
    rw [hq', D.quotientReading_sub_criticalPointCorrection_apply hk y r c (s k) hwk hne,
      add_sub_cancel_left, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  have hzR : z ∈ Metric.ball (0 : StdSpace ι) R := mem_ball_zero_iff.2 (hz.trans_le hrR)
  have hev : q' - D.quotientModel k y (s k) c =ᶠ[nhds z] fun w ↦ (1 - χ w) • (Er w - c) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzR) fun w hw ↦ (hU w hw).2
  have hEd : HasFDerivAt (fun w ↦ Er w - c) (fderiv ℝ (fun w ↦ Er w - c) z) z :=
    (((hU z hzR).1.sub contDiffAt_const).differentiableAt two_ne_zero).hasFDerivAt
  have hχd : HasFDerivAt χ (fderiv ℝ χ z) z :=
    ((contDiff_chartCutoff (n := 1) r).differentiable one_ne_zero z).hasFDerivAt
  have hd := ((hχd.const_sub 1).smul hEd).congr_of_eventuallyEq hev
  have hq'd := hd.differentiableAt.add
    ((D.contDiff_quotientModel (n := 1) k y (s k) c).differentiable one_ne_zero z)
  rw [sub_add_cancel] at hq'd
  refine ⟨hq'd, ?_⟩
  -- The bounds on `E - c`, its derivative and that of `χ` at `z`.
  set A := C * (r + κ / r + ‖c‖ / r ^ 2)
  have hh := (hEk y hy hy₁ hdel z hzR).2.2 r c hr hz.le hrR
  have hE0 : ‖Er z - c‖ ≤ A * r ^ 2 := by
    simpa only [norm_iteratedFDeriv_zero] using hh 0 (by norm_num)
  have hE1 : ‖fderiv ℝ (fun w ↦ Er w - c) z‖ ≤ A * r := by
    simpa only [norm_iteratedFDeriv_one, Nat.reduceSub, pow_one] using hh 1 (by norm_num)
  have hχ1 : ‖fderiv ℝ χ z‖ ≤ Cχ / r := by
    simpa only [norm_iteratedFDeriv_one, pow_one] using hCχ 1 le_rfl r hr z
  have hχ0 : ‖1 - χ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [chartCutoff_nonneg r z, chartCutoff_le_one r z]
  rw [hd.fderiv]
  calc _ ≤ ‖1 - χ z‖ * ‖fderiv ℝ (fun w ↦ Er w - c) z‖ + ‖fderiv ℝ χ z‖ * ‖Er z - c‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_smul (1 - χ z) _).le ?_)
        rw [norm_smulRight_apply, norm_neg]
    _ ≤ 1 * (A * r) + Cχ / r * (A * r ^ 2) := by gcongr
    _ = (1 + Cχ) * C * (κ + r ^ 2 + ‖c‖ / r) := by
        simp only [A]
        field_simp
        ring

end IsAsymptoticallyHolomorphic

end RescaledUnitaryCharts

end SymplecticGeometry

end
