/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient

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
  `SymplecticGeometry.RescaledUnitaryCharts.reading_mul_exp_eventuallyEq_quotientReading_peakPair`
  is its form near the centre, with the Gaussian `exp (-‖·‖ ^ 2 / 4)`.
* `SymplecticGeometry.RescaledUnitaryCharts.half_le_norm_peakPair_self`,
  `SymplecticGeometry.RescaledUnitaryCharts.eventually_half_le_norm_peakPair_self`: the norm
  hypotheses of the Lefschetz estimates at the centre, with `η = 1`.
* `SymplecticGeometry.RescaledUnitaryCharts.isAsymptoticallyHolomorphic_peakPair_fst`,
  `SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.peakPair_snd`: the
  components are asymptotically holomorphic along every sequence of centres.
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

/-- **The reading divided by the Gaussian, near the centre.** For `ρ₀ > 0`, `k₀ ≤ k` with
`k ≠ 0` and `c ≠ 0`, near `0` the reading of `s` at `a` times `exp (‖y‖ ^ 2 / 4)` is `c⁻¹` times
the reading of the pencil quotient of the pair `D.peakPair k a c s`. -/
theorem reading_mul_exp_eventuallyEq_quotientReading_peakPair (hρ₀ : 0 < ρ₀) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {c : ℂ} (hc : c ≠ 0) (s : Π y, PowerBundle P k y) :
    (fun y ↦ D.reading k a s y * Real.exp (‖y‖ ^ 2 / 4)) =ᶠ[𝓝 0]
      fun y ↦ c⁻¹ * D.quotientReading k a (D.peakPair k a c s) y := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  have h6 : ‖(0 : StdSpace ι)‖ < (k : ℝ) ^ (1 / 6 : ℝ) := by
    rw [norm_zero]
    exact Real.rpow_pos_of_pos hkpos _
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (mul_pos hρ₀ (Real.sqrt_pos.2 hkpos))),
    div_peakFunction_eventuallyEq k (fun y ↦ c * D.reading k a s y) h6] with y hy hdiv
  rw [D.quotientReading_peakPair_eqOn hk a c s hy]
  beta_reduce
  rw [hdiv]
  field_simp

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
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  have h0 : (0 : StdSpace ι) ∈ ball 0 (ρ₀ * √k) :=
    mem_ball_self (mul_pos hρ₀ (Real.sqrt_pos.2 hkpos))
  -- Near `0`, the reading of the peak section is the cut-off Gaussian, which is the Gaussian
  -- there, so the quotient is `c * f * exp (‖y‖ ^ 2 / 4)` for `f` the reading of `s`.
  have hq₁ : D.quotientReading k a (D.peakPair k a c s) =ᶠ[𝓝 0]
      fun y ↦ c * D.reading k a s y / peakFunction k y :=
    (D.quotientReading_peakPair_eqOn hk a c s).eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hq := hq₁.trans (div_peakFunction_eventuallyEq k (fun y ↦ c * D.reading k a s y)
    (by rw [norm_zero]; positivity))
  have hqd : DifferentiableAt ℝ (D.quotientReading k a (D.peakPair k a c s)) 0 :=
    (((differentiableAt_const c).mul hs).mul
      ((contDiff_ofReal_exp_norm_sq_div_four (n := 1)).differentiable one_ne_zero
        0)).congr_of_eventuallyEq hq
  -- So the quotient times the Gaussian is `c • f` near `0`, and its model `∂` at `0` is the
  -- flat `∂` of the quotient.
  have hqG : (fun y ↦ D.quotientReading k a (D.peakPair k a c s) y * Real.exp (-‖y‖ ^ 2 / 4))
      =ᶠ[𝓝 0] c • D.reading k a s := by
    filter_upwards [hq] with y hy
    have he : ‖y‖ ^ 2 / 4 + -‖y‖ ^ 2 / 4 = 0 := by ring
    rw [hy, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, he, Real.exp_zero,
      Complex.ofReal_one, mul_one, Pi.smul_apply, smul_eq_mul]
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
  set t := D.peakPair k a c s
  have ht : D.peakPair k a c (s - c⁻¹ • D.criticalPointCorrection k a r w t) =
      fun y ↦ ((t y).1, (t y).2 - D.criticalPointCorrection k a r w t y) := by
    funext y
    simp [t, smul_sub, smul_inv_smul₀ hc]
  rw [ht]
  refine D.quotientReading_sub_criticalPointCorrection_eqOn hk a hrk w fun z hz ↦ ?_
  have hz1 : ‖z‖ ≤ 1 := by
    rw [mem_closedBall_zero_iff] at hz
    linarith
  rw [fst_peakPair, D.reading_peakSection hk a (closedBall_subset_ball hrk hz)]
  exact norm_pos_iff.1 ((Real.exp_pos _).trans_le
    (exp_neg_one_div_four_le_norm_peakFunction (Nat.one_le_iff_ne_zero.2 hk0) hz1))

end RescaledUnitaryCharts

end SymplecticGeometry

end
