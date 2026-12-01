/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The derivative of `∂` at the centre of the change near a zero of `∇′s`

Let `s₁` be an asymptotically holomorphic sequence of sections that is uniformly transverse to
`∂` with constant `η > 0`, and let `a` be a point where the `(1,0)`-part of `D_k s₁ k` vanishes.
The change of `s₁ k` near `a` set up in `Complement/Modification/Local.lean` is
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))`. This file shows
that the change keeps the derivative at the centre of the reading of `∂` bounded below by
`η - C k^(-1/2)`, with `C` independent of `k`, of `a` and of the radius `0 < r ≤ r₀`.

The argument compares both `∂ s` and `∂ s₁` with the Gaussian `(1,0)`-derivative
`SymplecticGeometry.gaussianDel (1 / 2)` of their readings divided by the Gaussian
(`SymplecticGeometry.RescaledUnitaryCharts.delReading_mul_gaussian`). Near the centre, these
quotients are `c⁻¹` times the quadratic model of the pencil quotient for `s`
(`quotientReading_peakPair_sub_smul_eqOn`) and `c⁻¹` times the pencil quotient itself for `s₁`
(`quotientReading_peakPair_eqOn`). Their difference vanishes at the centre, and its derivatives
of order one and two there are `O(k^(-1/2))`
(`exists_norm_quotientReading_sub_quotientModel_le_uniform` at `z = 0`), so the derivatives at
the centre of their `gaussianDel` differ by `O(k^(-1/2))`
(`SymplecticGeometry.norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_zero_le`). For `s₁`, the
reading of `∂` vanishes at the centre (`norm_delReading_zero`), so uniform transversality bounds
its derivative there below by `η` (`le_delTransversalityQuantity_iff`).

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_delReading_zero_sub_le`: at the
  centre, the derivative of the reading of `∂ s` is within `C k^(-1/2)` times the `2`-jet of `q`
  of the derivative of `gaussianDel (1 / 2) (q ∘ e) ∘ e.symm`, where the reading of `s` is `q`
  times the Gaussian on the ball of radius `2`.
* `SymplecticGeometry.RescaledUnitaryCharts.reading_mul_exp_eventuallyEq_quotientReading_peakPair`,
  `SymplecticGeometry.RescaledUnitaryCharts.reading_sub_smul_mul_exp_eventuallyEq_quotientModel`:
  near the centre, the readings of `s₁ k` and of the changed section, divided by the Gaussian,
  are `c⁻¹` times the pencil quotient of the pair and `c⁻¹` times its quadratic model.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_sub_mul_norm_le_norm_fderiv_delReading_change`:
  the lower bound `(η - C k^(-1/2)) ‖v‖ ≤ ‖D(∂ s)(0) v‖` for the changed section.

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
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **The derivative of the reading of `∂ s` at the centre.** On a boundaryless manifold, for
rescaled unitary charts of radius `ρ₀ > 0`, there is `C ≥ 0` such that, for all large `k`, every
centre `x`, every section `s` and every `q` with `D.reading k x s y = q y * exp (-‖y‖ ^ 2 / 4)`
on the ball of radius `2` and `q` of class `C²` at `0`: the real derivative at `0` of the reading
of `∂ s` is within `C * k ^ (-1/2) * jetNormAt ℝ 2 q 0` in operator norm of the derivative at
`0` of `gaussianDel (1 / 2) (q ∘ e)` composed with `e.symm`, for
`e = complexToRealEuclideanIsometry ι`. -/
theorem exists_norm_fderiv_delReading_zero_sub_le [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y)
      (q : StdSpace ι → ℂ),
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s y = q y * Real.exp (-‖y‖ ^ 2 / 4)) →
      ContDiffAt ℝ 2 q 0 →
        ‖fderiv ℝ (D.delReading k x s) 0 -
            (fderiv ℝ (gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)) 0).comp
              ((complexToRealEuclideanIsometry ι).symm.toContinuousLinearEquiv :
                StdSpace ι →L[ℝ] EuclideanSpace ℂ ι)‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) * jetNormAt ℝ 2 q 0 := by
  obtain ⟨C, hC0, hC⟩ := D.delReading_mul_gaussian hρ₀
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop k₀] with k hk hk₀ x s q hsq hq
  set e := complexToRealEuclideanIsometry ι
  have h0 : (0 : StdSpace ι) ∈ ball 0 2 := mem_ball_self two_pos
  have hqe : ContDiffAt ℝ (1 + 1) (q ∘ e) 0 :=
    (show ContDiffAt ℝ 2 q (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  have hgd : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e)) (e.symm 0) := by
    rw [map_zero]
    exact (contDiffAt_gaussianDel (1 / 2) (n := 1) hqe).differentiableAt one_ne_zero
  have hΨ : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    hgd.comp 0 e.symm.differentiable.differentiableAt
  have hΦ : DifferentiableAt ℝ
      (fun w ↦ (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) • (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) w) 0 :=
    (differentiableAt_ofReal_gaussian 0).smul hΨ
  -- The reading of `s` is `q` times the Gaussian near `0`, so it is `C²` there.
  have hs : ContDiffAt ℝ (1 + 1 : ℕ∞) (D.reading k x s) 0 := by
    have hG : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) 0 :=
      contDiff_ofReal_gaussian.contDiffAt
    exact (hq.mul hG).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hsq)
  have hF : DifferentiableAt ℝ (D.delReading k x s) 0 :=
    (D.contDiffAt_delReading (n := 1) (D.zero_mem_chart_target hk₀ x) hs).differentiableAt
      (by simp)
  have hfd := fderiv_ofReal_gaussian_smul_zero hΨ
  have hcr : fderiv ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 =
      (fderiv ℝ (gaussianDel (1 / 2) (q ∘ e)) 0).comp
        (e.symm.toContinuousLinearEquiv : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
    have h := e.symm.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ)
      (f := gaussianDel (1 / 2) (q ∘ e)) (x := (0 : StdSpace ι))
    rwa [map_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  rw [← hcr, ← hfd, ← fderiv_sub hF hΦ]
  exact (norm_fderiv_le_jetNormAt le_rfl _ _).trans (hk x s q hsq 0 h0 hq)

omit [DecidableEq ι] in
/-- A complex number is its product with `exp (‖y‖ ^ 2 / 4)` and with `exp (-‖y‖ ^ 2 / 4)`. -/
private theorem eq_mul_exp_mul_exp_neg (w : ℂ) (y : StdSpace ι) :
    w = w * Real.exp (‖y‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / 4) := by
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show ‖y‖ ^ 2 / 4 + -‖y‖ ^ 2 / 4 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, mul_one]

/-- For `η > 0`, at a centre `a` where the `(1,0)`-part of `D_k s` vanishes, if `η` is at most
the transversality quantity of `∂ s` at `a`, the derivative at `0` of the reading of `∂ s` is
bounded below by `η`. In dimension zero both sides vanish. -/
private theorem mul_norm_le_norm_fderiv_delReading_of_oneZeroPart_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) {a : M} {s : Π y, PowerBundle P k y}
    (hs : DifferentiableAt ℝ (D.reading k a s) 0)
    (ha : J.oneZeroPart (powerConnection α k s a) = 0)
    (ht : η ≤ D.delTransversalityQuantity k s a) (v : StdSpace ι) :
    η * ‖v‖ ≤ ‖fderiv ℝ (D.delReading k a s) 0 v‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim v 0]
  · refine (D.le_delTransversalityQuantity_iff k s a).1 ht ?_ v
    rw [D.norm_delReading_zero hg hα hρ₀ hk hk0 hs, ha]
    exact lt_of_eq_of_lt (by simp) hη

omit [DecidableEq ι] in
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

/-- **The changed section divided by the Gaussian, near the centre.** For `k₀ ≤ k` with
`k ≠ 0`, `0 < r ≤ 2` with `r / 2 < ρ₀ * √k`, and `c ≠ 0`, near `0` the reading at `a` of the
changed section `s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s)` times
`exp (‖y‖ ^ 2 / 4)` is `c⁻¹` times the quadratic model `D.quotientModel k a (D.peakPair k a c s) w`.
-/
theorem reading_sub_smul_mul_exp_eventuallyEq_quotientModel {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ}
    (hc : c ≠ 0) (w : ℂ) (s : Π y, PowerBundle P k y) :
    (fun y ↦ D.reading k a (s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s)) y *
        Real.exp (‖y‖ ^ 2 / 4)) =ᶠ[𝓝 0]
      fun y ↦ c⁻¹ * D.quotientModel k a (D.peakPair k a c s) w y := by
  have h6 : ‖(0 : StdSpace ι)‖ < (k : ℝ) ^ (1 / 6 : ℝ) := by
    rw [norm_zero]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)) _
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)),
    div_peakFunction_eventuallyEq k (fun y ↦ c * D.reading k a
      (s - c⁻¹ • D.criticalPointCorrection k a r w (D.peakPair k a c s)) y) h6] with y hy hdiv
  rw [← D.quotientReading_peakPair_sub_smul_eqOn hk hk0 a hr2 hrk hc w s
    (ball_subset_closedBall hy), D.quotientReading_peakPair_eqOn hk a c _
    (ball_subset_ball hrk.le hy)]
  beta_reduce
  rw [hdiv]
  field_simp

variable [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The derivative of `∂` at the centre of the change.** Let the metric of `M` be
`g(u, w) = σ(u, J w)` for a compatible `J`, let `ρ₀ > 0` and `η > 0`, and let `s₁` be an
asymptotically holomorphic sequence of sections, uniformly transverse to `∂` with constant `η`.
Let `c ≠ 0` with `‖c • s₁ k y‖ ≤ 2` everywhere for `k` large. There are `C` and `r₀ > 0` such
that, for `k` large, at every centre `a` where the `(1,0)`-part of `D_k s₁ k` vanishes, for every
`0 < r ≤ r₀` and every `v`, the changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` satisfies
`(η - C * k ^ (-1/2)) * ‖v‖ ≤ ‖D(∂ s)(0) v‖`, for `∂ s` read in the chart centred at `a`
(`SymplecticGeometry.RescaledUnitaryCharts.delReading`). The factor in front of `η` is `1`. -/
theorem exists_sub_mul_norm_le_norm_fderiv_delReading_change
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (htd : D.IsUniformlyTransverseDel η s₁) {c : ℂ} (hc : c ≠ 0)
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ C : ℝ, ∃ r₀ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ v : StdSpace ι, (η - C * (k : ℝ) ^ (-1 / 2 : ℝ)) * ‖v‖ ≤
          ‖fderiv ℝ (D.delReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))) 0 v‖ := by
  obtain ⟨Cg, hCg0, hCg⟩ := D.exists_norm_fderiv_delReading_zero_sub_le hρ₀
  obtain ⟨R, hR, CE, hE⟩ := D.exists_norm_quotientReading_sub_quotientModel_le_uniform hg hJ hα
    hρ₀ one_pos (t := fun k a ↦ D.peakPair k a c (s₁ k))
    (fun x ↦ D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁ x)
    (fun x ↦ IsAsymptoticallyHolomorphic.peakPair_snd D hs c x)
  have hs' := (D.isAsymptoticallyHolomorphic_def s₁).1 hs
  obtain ⟨B, hB⟩ := hs'.2 2
  set e := complexToRealEuclideanIsometry ι
  set K := jetNormAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (‖y‖ ^ 2 / 4) : ℂ)) 0
  set n := (Fintype.card ι : ℝ)
  set C' := ‖c⁻¹‖ * (2 * |CE|)
  refine ⟨Cg * (2 * (4 * B * K) + C') + 2 * n * C', 2, two_pos, ?_⟩
  filter_upwards [hCg, hE, hB, hs'.1, D.eventually_half_le_norm_peakPair_self hρ₀ c hcs,
    D.isUniformlyTransverseDel_def.1 htd,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hCgk hEk hBk hsk hnk htdk hk hk0 hkρ a ha r hr hr2 v
  have hk1 : (k : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0) (by norm_num)
  set t := D.peakPair k a c (s₁ k)
  set s := s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 t
  have hsd : DifferentiableAt ℝ (D.reading k a (s₁ k)) 0 :=
    (hsk a).1.differentiableAt (by simp)
  -- The error of the quadratic model and its first two derivatives at the centre.
  obtain ⟨e0, e1, e2⟩ := hEk a (hnk a).1 (hnk a).2
    (D.delFunction_pencilQuotient_peakPair_eq_zero hg hα hρ₀ hk hk0 a c hsd ha) 0
    (mem_ball_self hR)
  set Er := D.quotientReading k a t - D.quotientModel k a t 0
  have hJE : jetNormAt ℝ 2 Er 0 ≤ 2 * (CE * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
    have h : jetNormAt ℝ 2 Er 0 = ‖Er 0‖ + ‖fderiv ℝ Er 0‖ + ‖iteratedFDeriv ℝ 2 Er 0‖ := by
      simp [jetNormAt_def, Finset.sum_range_succ, norm_iteratedFDeriv_one]
    rw [norm_zero] at e0 e1 e2
    have h0 : CE * ((k : ℝ) ^ (-1 / 2 : ℝ) * 0 + 0 ^ 3) = 0 := by ring
    have h1 : CE * ((k : ℝ) ^ (-1 / 2 : ℝ) + 0 ^ 2) = CE * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    have h2 : CE * ((k : ℝ) ^ (-1 / 2 : ℝ) + 0) = CE * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    rw [h0] at e0
    rw [h1] at e1
    rw [h2] at e2
    linarith
  -- The readings divided by the Gaussian, and their germs at the centre.
  set q₁ : StdSpace ι → ℂ := fun y ↦ D.reading k a (s₁ k) y * Real.exp (‖y‖ ^ 2 / 4)
  set q : StdSpace ι → ℂ := fun y ↦ D.reading k a s y * Real.exp (‖y‖ ^ 2 / 4)
  have hr1 : r / 2 < ρ₀ * √k := by linarith
  have hq₁e : q₁ =ᶠ[𝓝 0] _ :=
    D.reading_mul_exp_eventuallyEq_quotientReading_peakPair hρ₀ hk hk0 a hc (s₁ k)
  have hqe : q =ᶠ[𝓝 0] _ :=
    D.reading_sub_smul_mul_exp_eventuallyEq_quotientModel hk hk0 a hr hr2 hr1 hc 0
      (s₁ k)
  have hq₁c : ContDiffAt ℝ 2 q₁ 0 :=
    ((hsk a).1.of_le (by simp)).mul
      contDiff_ofReal_exp_norm_sq_div_four.contDiffAt
  have hqc : ContDiffAt ℝ 2 q 0 :=
    (contDiffAt_const.mul (D.contDiff_quotientModel k a t 0).contDiffAt).congr_of_eventuallyEq
      hqe
  have hdq : q - q₁ =ᶠ[𝓝 0] (-c⁻¹) • Er := by
    filter_upwards [hqe, hq₁e] with y h h'
    simp only [Pi.sub_apply, Pi.smul_apply, h, h', Er, smul_eq_mul]
    ring
  -- Bounds on the `2`-jets at the centre.
  have hJd : jetNormAt ℝ 2 (q - q₁) 0 ≤ ‖c⁻¹‖ * (2 * (CE * (k : ℝ) ^ (-1 / 2 : ℝ))) := by
    rw [jetNormAt_congr_of_eventuallyEq 2 hdq, jetNormAt_smul, norm_neg]
    gcongr
  have hJd' : jetNormAt ℝ 2 (q - q₁) 0 ≤ C' * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    refine hJd.trans ?_
    calc ‖c⁻¹‖ * (2 * (CE * (k : ℝ) ^ (-1 / 2 : ℝ))) ≤
        ‖c⁻¹‖ * (2 * (|CE| * (k : ℝ) ^ (-1 / 2 : ℝ))) := by
          gcongr
          exact le_abs_self CE
      _ = C' * (k : ℝ) ^ (-1 / 2 : ℝ) := by simp only [C']; ring
  have hK : 0 ≤ K := jetNormAt_nonneg _ _ _
  have hb : jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 ≤ B := by
    have h := (hBk a).1
    rwa [jetNorm_def] at h
  have hJ₁ : jetNormAt ℝ 2 q₁ 0 ≤ 4 * B * K := by
    have h : jetNormAt ℝ 2 q₁ 0 ≤ 2 ^ 2 * jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 * K :=
      jetNormAt_fun_mul_le ((hsk a).1.of_le (by simp))
        (contDiff_ofReal_exp_norm_sq_div_four (E := StdSpace ι) (n := 2)).contDiffAt
    calc jetNormAt ℝ 2 q₁ 0 ≤ 2 ^ 2 * jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 * K := h
      _ ≤ 2 ^ 2 * B * K := by gcongr
      _ = 4 * B * K := by norm_num
  have hJq : jetNormAt ℝ 2 q 0 ≤ 4 * B * K + C' := by
    have h := jetNormAt_add_le (f := q₁) (g := q - q₁) hq₁c (hqc.sub hq₁c)
    rw [add_sub_cancel] at h
    have : C' * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ C' := mul_le_of_le_one_right (by positivity) hk1
    linarith
  -- The derivatives at the centre of the two `gaussianDel`.
  have hqe2 : ContDiffAt ℝ 2 (q ∘ e) 0 :=
    (show ContDiffAt ℝ 2 q (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  have hq₁e2 : ContDiffAt ℝ 2 (q₁ ∘ e) 0 :=
    (show ContDiffAt ℝ 2 q₁ (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  have h2 : ‖iteratedFDeriv ℝ 2 (q ∘ e - q₁ ∘ e) 0‖ ≤ jetNormAt ℝ 2 (q - q₁) 0 := by
    rw [← Pi.sub_comp, e.norm_iteratedFDeriv_comp_right,
      map_zero]
    exact norm_iteratedFDeriv_le_jetNormAt le_rfl _ _
  have h0 : ‖(q ∘ e) 0 - (q₁ ∘ e) 0‖ ≤ jetNormAt ℝ 2 (q - q₁) 0 := by
    rw [Function.comp_apply, Function.comp_apply, map_zero, ← Pi.sub_apply]
    exact norm_le_jetNormAt _ _ _
  set A := fderiv ℝ (gaussianDel (1 / 2) (q ∘ e)) 0
  set A₁ := fderiv ℝ (gaussianDel (1 / 2) (q₁ ∘ e)) 0
  have hAA : ‖A - A₁‖ ≤ 2 * n * (C' * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
    have hhalf : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    calc ‖A - A₁‖ ≤ n * (jetNormAt ℝ 2 (q - q₁) 0 + 1 * jetNormAt ℝ 2 (q - q₁) 0) :=
          (norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_zero_le (1 / 2) hqe2 hq₁e2).trans
            (by gcongr)
      _ = 2 * n * jetNormAt ℝ 2 (q - q₁) 0 := by ring
      _ ≤ 2 * n * (C' * (k : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
  -- The comparison of `∂ s` and `∂ s₁` through `gaussianDel`.
  have hL := hCgk a s q (fun y _ ↦ eq_mul_exp_mul_exp_neg _ y) hqc
  have hL₁ := hCgk a (s₁ k) q₁ (fun y _ ↦ eq_mul_exp_mul_exp_neg _ y) hq₁c
  have hlow := D.mul_norm_le_norm_fderiv_delReading_of_oneZeroPart_eq_zero hg hα hρ₀ hη hk hk0
    hsd ha (htdk a) v
  set P : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι :=
    (e.symm.toContinuousLinearEquiv : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι)
  set L := fderiv ℝ (D.delReading k a s) 0
  set L₁ := fderiv ℝ (D.delReading k a (s₁ k)) 0
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simp only [P, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map, one_mul, le_refl]
  have hsplit : L₁ - L = (L₁ - A₁.comp P) - (L - A.comp P) - (A - A₁).comp P := by
    rw [ContinuousLinearMap.sub_comp]
    abel
  have hAP : ‖(A - A₁).comp P‖ ≤ 2 * n * (C' * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul hAA hP (norm_nonneg _) (by positivity))
  have hCk : 0 ≤ Cg * (k : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  have hΔ : ‖L₁ - L‖ ≤
      (Cg * (2 * (4 * B * K) + C') + 2 * n * C') * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [hsplit]
    have h₁ := norm_sub_le (L₁ - A₁.comp P - (L - A.comp P)) ((A - A₁).comp P)
    have h₂ := norm_sub_le (L₁ - A₁.comp P) (L - A.comp P)
    have h₃ := mul_le_mul_of_nonneg_left hJ₁ hCk
    have h₄ := mul_le_mul_of_nonneg_left hJq hCk
    linarith
  have htri : ‖L₁ v‖ ≤ ‖L v‖ + ‖(L₁ - L) v‖ := by
    rw [sub_apply]
    exact norm_le_norm_add_norm_sub' _ _
  have hfin := mul_le_mul_of_nonneg_right hΔ (norm_nonneg v)
  have hop := (L₁ - L).le_opNorm v
  rw [sub_mul]
  linarith

end RescaledUnitaryCharts

end SymplecticGeometry

end
