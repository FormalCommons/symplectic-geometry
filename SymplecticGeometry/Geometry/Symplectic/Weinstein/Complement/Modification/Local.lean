/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BallBoundary
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The change of a section near a zero of `∇′s`: the setup

Giroux's construction of quasiholomorphic sections changes an asymptotically holomorphic section
`s₁` near each point `a` where the `(1,0)`-part of its covariant derivative vanishes. This file
sets up that change at one point, in the chart of rescaled unitary charts `D` centred at `a`.

The change is the critical-point correction of the Lefschetz part
(`SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection`), applied to the pair
`t k a = D.peakPair k a c (s₁ k)`, which is `fun y ↦ (D.peakSection k a y, c • s₁ k y)`. Near
`a` its pencil quotient is `c` times the reading of `s₁ k` divided by the Gaussian. For
`c = C₀⁻¹`, with `C₀ ≥ 1` a bound on `‖s₁ k y‖` for `k` large, the pair has norm `1` at `a`, so
the hypotheses `1 / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖` of the Lefschetz estimates hold with
`η = 1`; and its components are asymptotically holomorphic along every sequence of centres,
which is what the uniform estimates of `Lefschetz/Perturbation/CriticalPoint/Uniform.lean` take.
At a zero of the `(1,0)`-part, `∂` of the pencil quotient vanishes at `a`, since the Gaussian
has no derivative at the centre. The changed section is
`s₁ k - c⁻¹ • D.criticalPointCorrection k a r w (t k a)`: it agrees with `s₁ k` off the image of
the chart ball of radius `r`, and on the closed ball of radius `r / 2` the reading of the pencil
quotient of its pair is the quadratic model `D.quotientModel k a (t k a) w`. In the proof of
Proposition 13 the radius `r` is then taken below the separation of the points given by
Lemma 15 (`IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`), and the
shift `w` is `0`.

Giroux's Lemma 16, the quantitative inverse function theorem, is not needed for this change:
the correction of the Lefschetz part replaces the pencil quotient by its quadratic model near
the point directly.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.peakPair`: the pair `(peak section at a, c • s)`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_peakPair_eqOn`: on the chart ball
  of radius `ρ₀ * √k`, the reading of the pencil quotient of the pair is `c` times the reading
  of `s` divided by the Gaussian;
  `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_peakPair_eventuallyEq` is its form
  near the centre, with the inverse Gaussian `exp (‖·‖ ^ 2 / 4)`.
* `SymplecticGeometry.RescaledUnitaryCharts.reading_eq_inv_mul_quotientReading_peakPair_mul`:
  on the unit ball, the reading of `s` is `c⁻¹` times the pencil quotient of the pair times the
  Gaussian; `SymplecticGeometry.RescaledUnitaryCharts.peakPair_sub_inv_smul` writes the pair for
  `s - c⁻¹ • u` as the pair for `s` with `u` taken off its second component.
* `SymplecticGeometry.RescaledUnitaryCharts.reading_fst_peakPair_ne_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.norm_quotientReading_peakPair_le`: on the unit ball
  the reading of the peak section has no zero, and the pencil quotient of the pair has norm at
  most `3` where `‖c • s‖ ≤ 2`.
* `SymplecticGeometry.RescaledUnitaryCharts.half_le_norm_peakPair_self`,
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_half_le_norm_peakPair_self`: the norm
  hypotheses of the Lefschetz estimates at the centre, with `η = 1`.
* `SymplecticGeometry.RescaledUnitaryCharts.isAsymptoticallyHolomorphic_peakPair_fst`,
  `SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.peakPair_snd`: the
  components are asymptotically holomorphic along every sequence of centres.
* `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_jetNormAt_two_reading_mul_exp_le`:
  the `2`-jet at the centre of the reading of `s₁` times the inverse Gaussian is bounded.
* `SymplecticGeometry.RescaledUnitaryCharts.flatDel_quotientReading_peakPair_zero`: at the
  centre, the flat `∂` of the reading of the pencil quotient is `c` times the model `∂` of the
  reading of `s`.
* `SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_peakPair_zero`,
  `SymplecticGeometry.RescaledUnitaryCharts.delFunction_pencilQuotient_peakPair_eq_zero`: at a
  zero of `J.oneZeroPart (powerConnection α k s a)`, `∂` of the pencil quotient vanishes at `a`.
* `SymplecticGeometry.RescaledUnitaryCharts.sub_smul_criticalPointCorrection_peakPair_apply`:
  the change is confined to the image of the chart ball of radius `r`.
* `SymplecticGeometry.RescaledUnitaryCharts.quotientReading_peakPair_sub_smul_eqOn`: on the
  closed ball of radius `r / 2`, the changed section has the quadratic model as pencil quotient.
* `RescaledUnitaryCharts.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`:
  near a point of the open ball of radius `r / 2`, the reading of the changed section is
  `c⁻¹` times the quadratic model times the Gaussian.
* `RescaledUnitaryCharts.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair`:
  the reading of the changed section is `C^m` on the chart ball, for `r ≤ 1`, if the section has
  `C^m` readings; `RescaledUnitaryCharts.contDiffAt_reading_criticalPointCorrection_peakPair`
  gives the same at `0` for the reading of the correction in the chart centred at any point.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_quotientModel_peakPair_le_uniform`: the
  quadratic model of the pair is bounded on a small ball, uniformly in `k` and in the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_quotientHessianForm_peakPair_le_uniform`:
  the Hessian form of the pair is bounded uniformly in `k` and in the centre, and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_quotientModel_peakPair_le_uniform`
  bounds every jet of its quadratic model on the unit ball in the same way.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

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

/-! ### The pair at a centre -/

/-- The **pair at a centre** `a`: the peak section at `a` and `c` times the section `s`. Its
pencil quotient is the quotient of `c • s` by the peak section. -/
noncomputable def peakPair (k : ℕ) (a : M) (c : ℂ) (s : Π y, PowerBundle P k y) :
    Π y, PowerBundle P k y × PowerBundle P k y :=
  fun y ↦ (D.peakSection k a y, c • s y)

@[simp]
theorem peakPair_apply (k : ℕ) (a : M) (c : ℂ) (s : Π y, PowerBundle P k y) (y : M) :
    D.peakPair k a c s y = (D.peakSection k a y, c • s y) :=
  (rfl)

/-- The first component of the pair at `a` is the peak section at `a`. -/
theorem fst_peakPair (k : ℕ) (a : M) (c : ℂ) (s : Π y, PowerBundle P k y) :
    (fun y ↦ (D.peakPair k a c s y).1) = D.peakSection k a := by
  funext y
  rw [peakPair_apply]

/-- The second component of the pair at `a` is `c • s`. -/
theorem snd_peakPair (k : ℕ) (a : M) (c : ℂ) (s : Π y, PowerBundle P k y) :
    (fun y ↦ (D.peakPair k a c s y).2) = c • s := by
  funext y
  rw [peakPair_apply, Pi.smul_apply]

/-- Changing `s` by `c⁻¹ • u` changes the second component of the pair at `a` by `u`: for
`c ≠ 0`, the pair for `s - c⁻¹ • u` is `fun y ↦ ((D.peakPair k a c s y).1,
(D.peakPair k a c s y).2 - u y)`. -/
theorem peakPair_sub_inv_smul (k : ℕ) (a : M) {c : ℂ} (hc : c ≠ 0)
    (s u : Π y, PowerBundle P k y) :
    D.peakPair k a c (s - c⁻¹ • u) =
      fun y ↦ ((D.peakPair k a c s y).1, (D.peakPair k a c s y).2 - u y) := by
  funext y
  simp [smul_sub, smul_inv_smul₀ hc]

/-- **The pencil quotient of the pair at a centre.** For `k₀ ≤ k`, on the ball of radius
`ρ₀ * √k`, the reading at `a` of the pencil quotient of the pair at `a` is `c` times the reading
of `s` divided by the Gaussian `peakFunction k`. -/
theorem quotientReading_peakPair_eqOn {k : ℕ} (hk : k₀ ≤ k) (a : M) (c : ℂ)
    (s : Π y, PowerBundle P k y) :
    Set.EqOn (D.quotientReading k a (D.peakPair k a c s))
      (fun y ↦ c * D.reading k a s y / peakFunction k y) (ball 0 (ρ₀ * √k)) := by
  intro y hy
  rw [quotientReading_def, fst_peakPair, snd_peakPair, reading_smul, Pi.smul_apply,
    smul_eq_mul, D.reading_peakSection hk a hy]

/-- **The pencil quotient of the pair near the centre.** For `ρ₀ > 0` and `k₀ ≤ k` with
`k ≠ 0`, near `0` the reading at `a` of the pencil quotient of the pair `D.peakPair k a c s` is
`c` times the reading of `s` times the inverse Gaussian `exp (‖y‖ ^ 2 / 4)`. -/
theorem quotientReading_peakPair_eventuallyEq (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) (c : ℂ) (s : Π y, PowerBundle P k y) :
    D.quotientReading k a (D.peakPair k a c s) =ᶠ[𝓝 0]
      fun y ↦ c * D.reading k a s y * Real.exp (‖y‖ ^ 2 / 4) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  have h6 : ‖(0 : StdSpace ι)‖ < (k : ℝ) ^ (1 / 6 : ℝ) := by
    rw [norm_zero]
    exact Real.rpow_pos_of_pos hkpos _
  exact ((D.quotientReading_peakPair_eqOn hk a c s).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self (mul_pos hρ₀ (Real.sqrt_pos.2 hkpos))))).trans
    (div_peakFunction_eventuallyEq k (fun y ↦ c * D.reading k a s y) h6)

/-- **The peak section has no zero on the unit ball.** For `k₀ ≤ k` with `k ≠ 0`, the reading at
`a` of the first component of the pair at `a`, the peak section at `a`, does not vanish at any
`w` with `‖w‖ ≤ 1` in the chart ball of radius `ρ₀ * √k`. -/
theorem reading_fst_peakPair_ne_zero {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) (c : ℂ)
    (s : Π y, PowerBundle P k y) {w : StdSpace ι} (hw : w ∈ ball 0 (ρ₀ * √k)) (hw1 : ‖w‖ ≤ 1) :
    D.reading k a (fun y ↦ (D.peakPair k a c s y).1) w ≠ 0 := by
  rw [fst_peakPair, D.reading_peakSection hk a hw]
  exact norm_pos_iff.1 ((Real.exp_pos _).trans_le
    (exp_neg_one_div_four_le_norm_peakFunction (Nat.one_le_iff_ne_zero.2 hk0) hw1))

/-- **The reading of a section through the pencil quotient of the pair.** For `k₀ ≤ k` with
`k ≠ 0` and `c ≠ 0`, at a point `w` with `‖w‖ ≤ 1` of the chart ball of radius `ρ₀ * √k`, the
reading at `a` of `s` is `c⁻¹` times the reading of the pencil quotient of the pair at `a` times
the Gaussian `peakFunction k`. -/
theorem reading_eq_inv_mul_quotientReading_peakPair_mul {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0)
    (a : M) {c : ℂ} (hc : c ≠ 0) (s : Π y, PowerBundle P k y) {w : StdSpace ι}
    (hw : w ∈ ball 0 (ρ₀ * √k)) (hw1 : ‖w‖ ≤ 1) :
    D.reading k a s w = c⁻¹ * D.quotientReading k a (D.peakPair k a c s) w * peakFunction k w := by
  have hP := D.reading_fst_peakPair_ne_zero hk hk0 a c s hw hw1
  rw [fst_peakPair, D.reading_peakSection hk a hw] at hP
  rw [D.quotientReading_peakPair_eqOn hk a c s hw]
  field_simp

/-- **The pencil quotient of the pair is bounded on the unit ball.** For `k₀ ≤ k` with `k ≠ 0`,
at a point `w` with `‖w‖ ≤ 1` of the chart ball of radius `ρ₀ * √k` such that `c • s` has norm
at most `2` at `(D.chart k a).symm w`, the reading at `a` of the pencil quotient of the pair at
`a` has norm at most `3`. -/
theorem norm_quotientReading_peakPair_le {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) (c : ℂ)
    {s : Π y, PowerBundle P k y} {w : StdSpace ι} (hw : w ∈ ball 0 (ρ₀ * √k)) (hw1 : ‖w‖ ≤ 1)
    (hs : ‖c • s ((D.chart k a).symm w)‖ ≤ 2) :
    ‖D.quotientReading k a (D.peakPair k a c s) w‖ ≤ 3 := by
  rw [D.quotientReading_peakPair_eqOn hk a c s hw, norm_div, norm_mul, norm_reading,
    ← norm_smul]
  have hp := exp_neg_one_div_four_le_norm_peakFunction (Nat.one_le_iff_ne_zero.2 hk0) hw1
  have he4 : 3 / 4 ≤ Real.exp (-1 / 4) := by
    have := Real.add_one_le_exp (-1 / 4)
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The norm hypotheses at the centre.** For `ρ₀ > 0` and `k₀ ≤ k` with `k ≠ 0`, if
`‖c • s a‖ ≤ 2`, the pair at `a` satisfies `1 / 2 ≤ ‖D.peakPair k a c s a‖ ≤
2 * ‖(D.peakPair k a c s a).1‖`: its first component has norm `1` at `a`. -/
theorem half_le_norm_peakPair_self (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M)
    (c : ℂ) {s : Π y, PowerBundle P k y} (hs : ‖c • s a‖ ≤ 2) :
    1 / 2 ≤ ‖D.peakPair k a c s a‖ ∧
      ‖D.peakPair k a c s a‖ ≤ 2 * ‖(D.peakPair k a c s a).1‖ := by
  rw [peakPair_apply, Prod.norm_def, D.norm_peakSection_self hρ₀ hk hk0]
  exact ⟨by norm_num [le_max_left], by norm_num [hs]⟩

/-- **The norm hypotheses at every centre.** For `ρ₀ > 0`, if `‖c • s k y‖ ≤ 2` everywhere for
`k` large, as for `c = C₀⁻¹` when `C₀ ≥ 1` bounds `‖s k y‖`, then for `k` large the pair at every
centre `a` satisfies the norm hypotheses `1 / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖` of the
Lefschetz estimates, with `η = 1`. -/
theorem eventually_half_le_norm_peakPair_self (hρ₀ : 0 < ρ₀) (c : ℂ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s k y‖ ≤ 2) :
    ∀ᶠ k in Filter.atTop, ∀ a : M, 1 / 2 ≤ ‖D.peakPair k a c (s k) a‖ ∧
      ‖D.peakPair k a c (s k) a‖ ≤ 2 * ‖(D.peakPair k a c (s k) a).1‖ := by
  filter_upwards [hs, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0]
    with k hs hk hk0 a
  exact D.half_le_norm_peakPair_self hρ₀ hk hk0 a c (hs a)

/-- Along every sequence of centres `x`, the first components of the pairs at `x k`, the peak
sections at `x k`, are asymptotically holomorphic. -/
theorem isAsymptoticallyHolomorphic_peakPair_fst [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (c : ℂ)
    (s : ∀ k : ℕ, Π y, PowerBundle P k y) (x : ℕ → M) :
    D.IsAsymptoticallyHolomorphic fun k y ↦ (D.peakPair k (x k) c (s k) y).1 := by
  rw [show (fun k y ↦ (D.peakPair k (x k) c (s k) y).1) = fun k ↦ D.peakSection k (x k) from
    funext fun k ↦ D.fst_peakPair k (x k) c (s k)]
  exact D.isAsymptoticallyHolomorphic_peakSection hg hJ hα hρ₀ x

/-- If `s` is asymptotically holomorphic, then along every sequence of centres `x` the second
components `c • s k` of the pairs at `x k` are asymptotically holomorphic. -/
theorem IsAsymptoticallyHolomorphic.peakPair_snd {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (c : ℂ) (x : ℕ → M) :
    D.IsAsymptoticallyHolomorphic fun k y ↦ (D.peakPair k (x k) c (s k) y).2 := by
  rw [show (fun k y ↦ (D.peakPair k (x k) c (s k) y).2) = fun k ↦ c • s k from
    funext fun k ↦ D.snd_peakPair k (x k) c (s k)]
  exact hs.const_smul D c

/-- **The `2`-jet at the centre of the reading times the inverse Gaussian.** If `s₁` is
asymptotically holomorphic, there is `B` such that, for `k` large, at every centre `a`, the
function `y ↦ D.reading k a (s₁ k) y * exp (‖y‖ ^ 2 / 4)` is `C^2` at `0` and its `2`-jet norm
at `0` is at most `B`. -/
theorem IsAsymptoticallyHolomorphic.exists_jetNormAt_two_reading_mul_exp_le
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁) :
    ∃ B, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ D.reading k a (s₁ k) y * Real.exp (‖y‖ ^ 2 / 4)) 0 ∧
        jetNormAt ℝ 2 (fun y : StdSpace ι ↦ D.reading k a (s₁ k) y * Real.exp (‖y‖ ^ 2 / 4))
          0 ≤ B := by
  have hs' := (D.isAsymptoticallyHolomorphic_def s₁).1 hs₁
  obtain ⟨B, hB⟩ := hs'.2 2
  set K := jetNormAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (‖y‖ ^ 2 / 4) : ℂ)) 0
  refine ⟨4 * B * K, ?_⟩
  filter_upwards [hB, hs'.1] with k hBk hsk a
  have hr : ContDiffAt ℝ 2 (D.reading k a (s₁ k)) 0 := (hsk a).1.of_le (by simp)
  have he : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (‖y‖ ^ 2 / 4) : ℂ)) 0 :=
    contDiff_ofReal_exp_norm_sq_div_four.contDiffAt
  refine ⟨hr.mul he, ?_⟩
  have hb : jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 ≤ B := by
    have h := (hBk a).1
    rwa [jetNorm_def] at h
  have hK : 0 ≤ K := jetNormAt_nonneg _ _ _
  calc _ ≤ 2 ^ 2 * jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 * K := jetNormAt_fun_mul_le hr he
    _ ≤ 2 ^ 2 * B * K := by gcongr
    _ = 4 * B * K := by norm_num

/-! ### `∂` of the pencil quotient at the centre -/

/-- For `ρ₀ > 0` and `k₀ ≤ k` with `k ≠ 0`, if the reading of `s` at `a` is differentiable at
`0`, the flat `∂` at `0` of the reading of the pencil quotient of the pair at `a` is `c` times the
model `∂` of the reading of `s` at `0`: near `0` the quotient is `c` times the reading of `s`
divided by the Gaussian, whose derivative vanishes at `0`. -/
theorem flatDel_quotientReading_peakPair_zero (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) (c : ℂ) {s : Π y, PowerBundle P k y}
    (hs : DifferentiableAt ℝ (D.reading k a s) 0) :
    flatDel (D.quotientReading k a (D.peakPair k a c s)) 0 =
      c • modelDel (D.reading k a s) 0 := by
  have hq := D.quotientReading_peakPair_eventuallyEq hρ₀ hk hk0 a c s
  have hqd : DifferentiableAt ℝ (D.quotientReading k a (D.peakPair k a c s)) 0 :=
    (((differentiableAt_const c).mul hs).mul
      ((contDiff_ofReal_exp_norm_sq_div_four (n := 1)).differentiable one_ne_zero
        0)).congr_of_eventuallyEq hq
  -- So the quotient times the Gaussian is `c • f` near `0`, and its model `∂` at `0` is the
  -- flat `∂` of the quotient.
  have hqG : (fun y ↦ D.quotientReading k a (D.peakPair k a c s) y * Real.exp (-‖y‖ ^ 2 / 4))
      =ᶠ[𝓝 0] c • D.reading k a s := by
    filter_upwards [hq] with y hy
    rw [hy, mul_assoc, ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one,
      Pi.smul_apply, smul_eq_mul]
  rw [← modelDel_smul, ← modelDel_congr_of_eventuallyEq hqG, modelDel_mul_gaussian hqd]
  ext v
  simp [gaussianConnectionForm_apply]

/-- **`∂` of the pencil quotient vanishes at the centre, in the chart.** For `ρ₀ > 0` and
`k₀ ≤ k` with `k ≠ 0`, let the metric of `M` be `g(u, w) = σ(u, J w)`, and let the reading of `s`
at `a` be differentiable at `0`. If the `(1,0)`-part of `D_k s` vanishes at `a`, the reading of
`∂` of the pencil quotient of the pair at `a` vanishes at `0`. -/
theorem quotientDelReading_peakPair_zero [DecidableEq ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M)
    (c : ℂ) {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k a s) 0)
    (h : J.oneZeroPart (powerConnection α k s a) = 0) :
    D.quotientDelReading k a (D.peakPair k a c s) 0 = 0 := by
  have hm : ‖modelDel (D.reading k a s) 0‖ = 0 := by
    rw [← D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hs, h]
    simp
  rw [← norm_eq_zero, D.norm_quotientDelReading_zero_eq_norm_flatDel hk,
    D.flatDel_quotientReading_peakPair_zero hρ₀ hk hk0 a c hs, norm_smul, hm, mul_zero]

/-- **`∂` of the pencil quotient vanishes at the centre.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.quotientDelReading_peakPair_zero`, `∂` of the pencil
quotient of the pair at `a` vanishes at `a`: this is the hypothesis of the Lefschetz estimates
at a critical point. -/
theorem delFunction_pencilQuotient_peakPair_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M)
    (c : ℂ) {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k a s) 0)
    (h : J.oneZeroPart (powerConnection α k s a) = 0) :
    J.delFunction (pencilQuotient k (D.peakPair k a c s)) a = 0 := by
  classical
  have h0 := D.norm_quotientDelReading_zero hg hk hk0 (x := a) (s := D.peakPair k a c s)
  rw [D.quotientDelReading_peakPair_zero hg hα hρ₀ hk hk0 a c hs h, norm_zero, eq_comm,
    mul_eq_zero] at h0
  exact (ContinuousLinearMap.opNorm_zero_iff _).1
    (h0.resolve_left (Real.rpow_pos_of_pos (by positivity) _).ne')

variable [DecidableEq ι]

/-! ### The changed section -/

/-- **The change is confined to the chart ball of radius `r`.** For `r > 0`, the section
`s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s)` agrees with `s` at every point
that is not the image under `(D.chart k a).symm` of a point of the open ball of radius `r`. -/
theorem sub_smul_criticalPointCorrection_peakPair_apply {k : ℕ} {a : M} {r : ℝ} (hr : 0 < r)
    (c w : ℂ) (s : Π y, PowerBundle P k y) {y : M}
    (hy : y ∉ (D.chart k a).symm '' ball 0 r) :
    (s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s)) y = s y := by
  rw [Pi.sub_apply, Pi.smul_apply, D.criticalPointCorrection_apply_eq_zero hr w _ hy, smul_zero,
    sub_zero]

/-- **The pencil quotient of the changed section.** For `c ≠ 0`, `k₀ ≤ k` with `k ≠ 0` and
`r ≤ 2` with `r / 2 < ρ₀ * √k`, on the closed ball of radius `r / 2` the reading at `a` of the
pencil quotient of the pair at `a` for the changed section
`s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s)` is the quadratic model
`D.quotientModel k a (D.peakPair k a c s) w` of the pair for `s`. -/
theorem quotientReading_peakPair_sub_smul_eqOn {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M)
    {r : ℝ} (hr : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0) (w : ℂ)
    (s : Π y, PowerBundle P k y) :
    Set.EqOn
      (D.quotientReading k a
        (D.peakPair k a c (s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s))))
      (D.quotientModel k a (D.peakPair k a c s) w) (closedBall 0 (r / 2)) := by
  rw [D.peakPair_sub_inv_smul k a hc]
  refine D.quotientReading_sub_criticalPointCorrection_eqOn hk a hrk w fun z hz ↦ ?_
  have hz1 : ‖z‖ ≤ 1 := by
    rw [mem_closedBall_zero_iff] at hz
    linarith
  exact D.reading_fst_peakPair_ne_zero hk hk0 a c s (closedBall_subset_ball hrk hz) hz1

/-- **The reading of the changed section on the inner ball.** For `k₀ ≤ k` with `k ≠ 0`,
`r ≤ 2` with `r / 2 < ρ₀ * √k`, and `c ≠ 0`, near every point `z` with `‖z‖ < r / 2` the reading
at `a` of `s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)` is `c⁻¹` times the
quadratic model `D.quotientModel k a (D.peakPair k a c s) 0` times the Gaussian
`exp (-‖·‖ ^ 2 / 4)`. -/
theorem reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0)
    (s : Π y, PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < r / 2) :
    D.reading k a (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) =ᶠ[𝓝 z]
      c⁻¹ • fun y ↦
        D.quotientModel k a (D.peakPair k a c s) 0 y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
  rw [mem_ball_zero_iff] at hy
  set s' := s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)
  have h₁ := D.quotientReading_peakPair_eqOn hk a c s'
    (mem_ball_zero_iff.2 (hy.trans hrk))
  have h₂ := D.quotientReading_peakPair_sub_smul_eqOn hk hk0 a hr hrk hc 0 s
    (mem_closedBall_zero_iff.2 hy.le)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk0)) (by norm_num)
  have hG := peakFunction_eqOn_ball k (mem_ball_zero_iff.2 (by linarith : ‖y‖ < _))
  rw [h₁] at h₂
  simp only at h₂
  rw [hG] at h₂
  rw [Pi.smul_apply, smul_eq_mul, ← h₂]
  field_simp

/-- **The reading of the changed section divided by the Gaussian.** Under the hypotheses of
`reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`, near every point `z` with
`‖z‖ < r / 2`, the reading at `a` of the changed section times `exp (‖·‖ ^ 2 / 4)` is `c⁻¹`
times the quadratic model `D.quotientModel k a (D.peakPair k a c s) 0`. -/
theorem reading_sub_smul_criticalPointCorrection_peakPair_mul_exp_eventuallyEq {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ}
    (hc : c ≠ 0) (s : Π y, PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < r / 2) :
    (fun y ↦ D.reading k a (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y *
        (Real.exp (‖y‖ ^ 2 / 4) : ℂ)) =ᶠ[𝓝 z]
      c⁻¹ • D.quotientModel k a (D.peakPair k a c s) 0 := by
  filter_upwards [D.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a hr
    hrk hc s hz] with y h
  rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
    mul_comm (Real.exp (-‖y‖ ^ 2 / 4) : ℂ),
    ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one]

variable [T2Space M]

/-- The correction at `a` of the pair at `a` has a `C^m` reading at `0` in the chart centred at
every point `y`, for `k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1` and `r < ρ₀ * √k`, if `s` has a `C^m`
reading at `0` in the chart centred at every point. -/
theorem contDiffAt_reading_criticalPointCorrection_peakPair {m : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k) (c w : ℂ)
    {s : Π y, PowerBundle P k y} (hs : ∀ y, ContDiffAt ℝ m (D.reading k y s) 0) (y : M) :
    ContDiffAt ℝ m (D.reading k y (D.criticalPointCorrection k a r w (D.peakPair k a c s))) 0 := by
  have hvρ : ∀ v ∈ closedBall (0 : StdSpace ι) r, v ∈ ball (0 : StdSpace ι) (ρ₀ * √k) :=
    fun v hv ↦ closedBall_subset_ball hrk hv
  have h₀ : ∀ v ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k a fun y ↦ (D.peakPair k a c s y).1) v := fun v hv ↦ by
    rw [fst_peakPair]
    exact ((contDiff_peakFunction k).contDiffAt.of_le (by exact_mod_cast le_top))
      |>.congr_of_eventuallyEq
      ((D.reading_peakSection hk a).eventuallyEq_of_mem (isOpen_ball.mem_nhds (hvρ v hv)))
  have h₁ : ∀ v ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k a fun y ↦ (D.peakPair k a c s y).2) v := fun v hv ↦ by
    rw [snd_peakPair, reading_smul]
    exact (D.contDiffAt_reading_of_forall_contDiffAt_zero hk a (hvρ v hv) hs).const_smul c
  have hne : ∀ v ∈ closedBall (0 : StdSpace ι) r,
      D.reading k a (fun y ↦ (D.peakPair k a c s y).1) v ≠ 0 := fun v hv ↦
    D.reading_fst_peakPair_ne_zero hk hk0 a c s (hvρ v hv)
      ((mem_closedBall_zero_iff.1 hv).trans hr1)
  exact D.contDiffAt_reading_criticalPointCorrection hk a hr hrk w h₀ h₁ hne y

/-- The changed section has a `C^m` reading at `a` on the ball of radius `ρ₀ * √k`, for `k₀ ≤ k`
with `k ≠ 0`, `0 < r ≤ 1` and `r < ρ₀ * √k`, if `s` has a `C^m` reading at `0` in the chart
centred at every point. -/
theorem contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair {m : ℕ∞} {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrk : r < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y}
    (hs : ∀ y, ContDiffAt ℝ m (D.reading k y s) 0) {z : StdSpace ι}
    (hz : ‖z‖ < ρ₀ * √k) :
    ContDiffAt ℝ m
      (D.reading k a (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))) z := by
  have hz' : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 hz
  rw [reading_sub, reading_smul]
  exact (D.contDiffAt_reading_of_forall_contDiffAt_zero hk a hz' hs).sub
    ((D.contDiffAt_reading_of_forall_contDiffAt_zero hk a hz'
      (D.contDiffAt_reading_criticalPointCorrection_peakPair hk hk0 a hr hr1 hrk c 0
        hs)).const_smul c⁻¹)

/-- **The quadratic model of the pair is bounded uniformly.** Let the metric of `M` be
`g(v, w) = σ(v, J w)` for a compatible pair, `α` a connection form and `ρ₀ > 0`. Let `s₁` be
asymptotically holomorphic, and `c` such that `‖c • s₁ k y‖ ≤ 2` everywhere for `k` large. There
are `0 < R ≤ 1` and `B` such that, for `k` large, at every point `a` where the `(1,0)`-part of
`D_k s₁` vanishes, the quadratic model `D.quotientModel k a (D.peakPair k a c (s₁ k)) 0` has norm
at most `B` on the open ball of radius `R`. -/
theorem exists_norm_quotientModel_peakPair_le_uniform [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁) {c : ℂ}
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ R > 0, R ≤ 1 ∧ ∃ B, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ w ∈ ball (0 : StdSpace ι) R,
        ‖D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w‖ ≤ B := by
  obtain ⟨R, hR, Ce, hCe⟩ := D.exists_norm_quotientReading_sub_quotientModel_le_uniform hg hJ hα
    hρ₀ one_pos (t := fun k a ↦ D.peakPair k a c (s₁ k))
    (D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁) (hs₁.peakPair_snd D c)
  refine ⟨min R 1, lt_min hR one_pos, min_le_right _ _, 3 + 2 * max Ce 0, ?_⟩
  filter_upwards [hCe, hcs, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs₁).1,
    D.eventually_half_le_norm_peakPair_self hρ₀ c hcs, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hCek hcsk hs₁k hnk hk hk0 hkρ a ha w hw
  rw [mem_ball_zero_iff, lt_min_iff] at hw
  have hw1 : ‖w‖ ≤ 1 := hw.2.le
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk0)) (by norm_num)
  have hdel := D.delFunction_pencilQuotient_peakPair_eq_zero hg hα hρ₀ hk hk0 a c
    ((hs₁k a).1.differentiableAt (by simp)) ha
  have he := (hCek a (hnk a).1 (hnk a).2 hdel w (mem_ball_zero_iff.2 hw.1)).1
  rw [Pi.sub_apply] at he
  have hq := D.norm_quotientReading_peakPair_le hk hk0 a c
    (mem_ball_zero_iff.2 (hw.2.trans hkρ)) hw1 (hcsk _)
  have hCe' : Ce * (κ * ‖w‖ + ‖w‖ ^ 3) ≤ max Ce 0 * 2 := by
    have hw3 : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
    refine (mul_le_mul_of_nonneg_right (le_max_left Ce 0) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) (le_max_right _ _)
  have := norm_sub_le (D.quotientReading k a (D.peakPair k a c (s₁ k)) w)
    (D.quotientReading k a (D.peakPair k a c (s₁ k)) w -
      D.quotientModel k a (D.peakPair k a c (s₁ k)) 0 w)
  rw [sub_sub_cancel] at this
  linarith

/-- **The Hessian form of the pair is bounded uniformly.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_norm_quotientModel_peakPair_le_uniform`, there
is `A` such that, for `k` large, at every point `a` where the `(1,0)`-part of `D_k s₁` vanishes,
the symmetrised complex Hessian `D.quotientHessianForm k a (D.peakPair k a c (s₁ k))` has norm at
most `A`. -/
theorem exists_norm_quotientHessianForm_peakPair_le_uniform [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁) {c : ℂ}
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ A, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 →
        ‖D.quotientHessianForm k a (D.peakPair k a c (s₁ k))‖ ≤ A := by
  obtain ⟨CE, hE⟩ := D.exists_jetNormAt_two_quotientReading_sub_quotientModel_le_uniform hg hJ
    hα hρ₀ one_pos (t := fun k a ↦ D.peakPair k a c (s₁ k))
    (D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁) (hs₁.peakPair_snd D c)
  obtain ⟨B, hB⟩ := hs₁.exists_jetNormAt_two_reading_mul_exp_le D
  refine ⟨‖c‖ * B + |CE|, ?_⟩
  filter_upwards [hE, hB, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs₁).1,
    D.eventually_half_le_norm_peakPair_self hρ₀ c hcs, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0]
    with k hEk hBk hsk hnk hk hk0 a ha
  have hk1 : (k : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0) (by norm_num)
  set t := D.peakPair k a c (s₁ k)
  set f := D.quotientModel k a t 0
  set qR := D.quotientReading k a t
  -- The `2`-jet of the error of the quadratic model at the centre.
  have hJE := hEk a (hnk a).1 (hnk a).2 (D.delFunction_pencilQuotient_peakPair_eq_zero hg hα
    hρ₀ hk hk0 a c ((hsk a).1.differentiableAt (by simp)) ha)
  -- Near the centre, the pencil quotient is `c` times the reading of `s₁ k` divided by the
  -- Gaussian, so its `2`-jet there is bounded by asymptotic holomorphy.
  set q₁ : StdSpace ι → ℂ := fun y ↦ D.reading k a (s₁ k) y * Real.exp (‖y‖ ^ 2 / 4)
  obtain ⟨hq₁c, hJ₁⟩ := hBk a
  have hq : qR =ᶠ[𝓝 0] c • q₁ :=
    (D.quotientReading_peakPair_eventuallyEq hρ₀ hk hk0 a c (s₁ k)).trans
      (.of_eq (funext fun y ↦ by simp [q₁, mul_assoc]))
  have hqRc : ContDiffAt ℝ 2 qR 0 := (hq₁c.const_smul c).congr_of_eventuallyEq hq
  have hJq : jetNormAt ℝ 2 qR 0 ≤ ‖c‖ * B := by
    rw [jetNormAt_congr_of_eventuallyEq 2 hq, jetNormAt_smul]
    gcongr
  -- So the `2`-jet of the model at the centre, and with it the Hessian form, are bounded.
  have hJf : jetNormAt ℝ 2 f 0 ≤ ‖c‖ * B + |CE| := by
    have hfe : f = qR - (qR - f) := (sub_sub_cancel qR f).symm
    have h := jetNormAt_sub_le hqRc (hqRc.sub (D.contDiff_quotientModel k a t 0).contDiffAt)
      (f := qR) (g := qR - f)
    rw [← hfe] at h
    have : CE * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ |CE| :=
      (mul_le_mul_of_nonneg_right (le_abs_self CE) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg CE) hk1)
    linarith
  rw [← D.fderiv_fderiv_quotientModel k a t 0 0]
  exact (norm_fderiv_fderiv_le_jetNormAt le_rfl f 0).trans hJf

/-- **The jets of the quadratic model of the pair are bounded uniformly.** Under the hypotheses
of `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_quotientModel_peakPair_le_uniform`,
there is `B` such that, for `k` large, at every point `a` where the `(1,0)`-part of `D_k s₁`
vanishes, every jet norm of the quadratic model `D.quotientModel k a (D.peakPair k a c (s₁ k)) 0`
is at most `B` at every `w` with `‖w‖ ≤ 1`. -/
theorem exists_jetNormAt_quotientModel_peakPair_le_uniform [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁) {c : ℂ}
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ B, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ w : StdSpace ι, ‖w‖ ≤ 1 →
        ∀ r : ℕ, jetNormAt ℝ r (D.quotientModel k a (D.peakPair k a c (s₁ k)) 0) w ≤ B := by
  obtain ⟨A, hA⟩ := D.exists_norm_quotientHessianForm_peakPair_le_uniform hg hJ hα hρ₀ hs₁ hcs
  refine ⟨3 + 5 / 2 * A, ?_⟩
  filter_upwards [hA, hcs, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀] with k hAk hcsk hk hk0 hkρ a ha w hw r
  set t := D.peakPair k a c (s₁ k)
  have hF := hAk a ha
  have hq0 : ‖D.quotientReading k a t 0 + 0‖ ≤ 3 := by
    rw [add_zero]
    exact D.norm_quotientReading_peakPair_le hk hk0 a c (mem_ball_self (one_pos.trans hkρ))
      (by simp) (hcsk _)
  have hw' : ‖w‖ ^ 2 / 2 + ‖w‖ + 1 ≤ 5 / 2 := by nlinarith [norm_nonneg w]
  have hFn := norm_nonneg (D.quotientHessianForm k a t)
  have := D.jetNormAt_quotientModel_le k a t 0 r w
  nlinarith

end RescaledUnitaryCharts

end SymplecticGeometry

end
