/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Analysis.Complex.GaussianDel.Transverse
import SymplecticGeometry.Analysis.Complex.Avoidance

/-!
# The local correction for `∂ s`

Let `D` be rescaled unitary charts of radius `ρ₀ > 0` on a boundaryless manifold, with `J`
compatible with `σ`. This file proves `RescaledUnitaryCharts.exists_local_correction_del`: for
sections whose reading in the chart at `x` has `3`-jet at most `B` and whose `∂̄` reading has
`2`-jet at most `B * k ^ (-1/2)` on the ball of radius `11 / 10`, subtracting a quadratic peak
section `D.quadraticPeakSection k x w` with `‖w‖ ≤ δ` makes the transversality quantity of `∂ s`
at least `δ / log (1 / δ) ^ p / 4` at the points of the image of a fixed ball. It is the
counterpart for `∂ s` of `RescaledUnitaryCharts.exists_local_correction`.

## Proof

The reading divided by the cut-off Gaussian, in the complex coordinates
`TauCeti.complexToRealEuclideanIsometry ι`, has bounded `3`-jet and conjugate Wirtinger
derivatives of size `O(k ^ (-1/2))` in `C²`
(`RescaledUnitaryCharts.exists_forall_jetNormAt_reading_div_peakFunction_comp_le`). Divided by a
constant `M ≥ 1`, it satisfies the hypotheses of the local step
`SymplecticGeometry.exists_isRealTransverseOn_gaussianDel_sub` for `δ / M` once `k` is large,
which gives `w'`; then `w = M • w'`. Since the reading of the quadratic peak section is
`quadraticPerturbation w` times the cut-off Gaussian (`reading_quadraticPeakSection`), the
reading of `∂ (s - D.quadraticPeakSection k x w)` is, up to an error of size `O(k ^ (-1/2))` in
`C¹` (`RescaledUnitaryCharts.delReading_mul_gaussian`), the Gaussian times `M` times the real
transverse map given by the local step. Multiplying by this factor
(`IsRealTransverseOn.smul_of_le_abs`) and adding the error (`IsRealTransverseOn.add_of_norm_le`)
keep real transversality up to a constant, and
`RescaledUnitaryCharts.exists_le_delTransversalityQuantity_of_isRealTransverseOn` turns it into a
lower bound on the transversality quantity. The constants are absorbed into one more power of
`log (1 / δ)` by `SymplecticGeometry.exists_pos_forall_mul_div_log_pow_le`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric

namespace SymplecticGeometry

/-- `gaussianDel c` is a local operator: functions that agree near `z` have `gaussianDel c`
agreeing near `z`. -/
theorem _root_.Filter.EventuallyEq.gaussianDel {σ : Type*} [Fintype σ] [DecidableEq σ] (c : ℝ)
    {f g : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ} (h : f =ᶠ[𝓝 z] g) :
    gaussianDel c f =ᶠ[𝓝 z] gaussianDel c g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [gaussianDel_def, gaussianDel_def, hy.wirtingerDeriv_eq, hy.eq_of_nhds]

/-- The `2`-jet of `quadraticPerturbation w` on the closed unit ball is at most a constant times
`‖w‖`. -/
theorem exists_jetNormAt_quadraticPerturbation_le (σ : Type*) [Fintype σ] :
    ∃ K, 0 ≤ K ∧ ∀ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (y : EuclideanSpace ℂ σ), ‖y‖ ≤ 1 →
      jetNormAt ℝ 2 (quadraticPerturbation w) y ≤ K * ‖w‖ := by
  classical
  choose K hK0 hK using fun a : σ ⊕ Sym2 σ ↦ exists_jetNormAt_le_of_isCompact (𝕜 := ℝ) (r := 2)
    ((contDiff_quadraticPerturbation (EuclideanSpace.single a (1 : ℂ))).restrict_scalars ℝ)
    (isCompact_closedBall (0 : EuclideanSpace ℂ σ) 1)
  refine ⟨∑ a, K a, Finset.sum_nonneg fun a _ ↦ hK0 a, fun w y hy ↦ ?_⟩
  have hw : quadraticPerturbation w =
      ∑ a, w a • quadraticPerturbation (EuclideanSpace.single a (1 : ℂ)) := by
    let φ : EuclideanSpace ℂ (σ ⊕ Sym2 σ) →+ (EuclideanSpace ℂ σ → ℂ) :=
      AddMonoidHom.mk' quadraticPerturbation quadraticPerturbation_add
    have h := map_sum φ (fun a ↦ w a • EuclideanSpace.single a (1 : ℂ)) Finset.univ
    simp only [φ, AddMonoidHom.mk'_apply, quadraticPerturbation_smul] at h
    rw [← h]
    congr 1
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (σ ⊕ Sym2 σ) ℂ).sum_repr w).symm
  rw [hw]
  refine (jetNormAt_sum_le (𝕜 := ℝ) (t := Finset.univ) fun a _ ↦
    (((contDiff_quadraticPerturbation _).restrict_scalars ℝ).const_smul (w a)).contDiffAt).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := jetNormAt_smul (𝕜 := ℝ) 2 (quadraticPerturbation (EuclideanSpace.single a 1)) y (w a)
  rw [Pi.smul_def] at h
  rw [h, mul_comm (K a)]
  exact mul_le_mul (PiLp.norm_apply_le w a) (hK a y (mem_closedBall_zero_iff.2 hy))
    (jetNormAt_nonneg _ _ _) (norm_nonneg _)

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **The local correction for `∂ s`.** On a boundaryless manifold, let `α` be a connection form,
`J` compatible with `σ`, `ρ₀ > 0`, `ι` nonempty and `B : ℝ`. There are `r₁ > 0`, `p > 0` and
`δ₀ > 0` such that for every `0 < δ < δ₀`, for all large `k`, every centre `x` and every section
`s` of `PowerBundle P k` whose reading in the chart at `x` is `C³` with `3`-jet norm at most `B`,
and whose `∂̄` reading has `2`-jet norm at most `B * k ^ (-1/2)`, at every point of the ball of
radius `11 / 10`, some `w` with `‖w‖ ≤ δ` makes the transversality quantity of
`∂ (s - D.quadraticPeakSection k x w)` at least `δ / log (1 / δ) ^ p / 4` at every point
`(D.chart k x)⁻¹ z` with `‖z‖ ≤ r₁`. -/
theorem exists_local_correction_del [Nonempty ι] (hα : IsCircleConnectionForm α)
    (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) (B : ℝ) :
    ∃ r₁ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ContDiffAt ℝ 3 (D.reading k x s) z ∧
          jetNormAt ℝ 3 (D.reading k x s) z ≤ B ∧
          jetNormAt ℝ 2 (D.dbarReading k x s) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : EuclideanSpace ℂ (ι ⊕ Sym2 ι), ‖w‖ ≤ δ ∧
          ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
            δ / Real.log (1 / δ) ^ p / 4 ≤
              D.delTransversalityQuantity k (s - D.quadraticPeakSection k x w)
                ((D.chart k x).symm z) := by
  set e := complexToRealEuclideanIsometry ι
  set G : StdSpace ι → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2 / 4)
  obtain ⟨C₁, hC₁⟩ := D.exists_forall_jetNormAt_reading_div_peakFunction_comp_le hρ₀ B
  set M : ℝ := max C₁ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hC₁M : C₁ ≤ M := le_max_left _ _
  obtain ⟨r₀, hr₀, p, hp, δ₁, hδ₁, hloc⟩ := exists_isRealTransverseOn_gaussianDel_sub ι (1 / 2)
  obtain ⟨Cg, hCg1, hCg⟩ := D.exists_le_delTransversalityQuantity_of_isRealTransverseOn hα hJ hρ₀
  obtain ⟨Cm, hCm0, hCm⟩ := D.delReading_mul_gaussian hρ₀
  obtain ⟨KQ, hKQ0, hKQ⟩ := exists_jetNormAt_quadraticPerturbation_le ι
  obtain ⟨LG, hLG0, hLG⟩ := exists_jetNormAt_le_of_isCompact (r := 1)
    (contDiff_gaussian (E := StdSpace ι)) (isCompact_closedBall (0 : StdSpace ι) 1)
  set mG : ℝ := Real.exp (-1 / 4)
  have hmG : 0 < mG := Real.exp_pos _
  -- The constant of real transversality after multiplication by `M * G`.
  set cA : ℝ := (M * mG) ^ 2 / (M * mG + M * LG)
  have hcA : 0 < cA := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_forall_mul_div_log_pow_le (c := cA / 2 / Cg) (C := 1 / 4)
    (by positivity) hδ₁ hM1 p
  set r₁ := min r₀ (1 / 2)
  refine ⟨r₁, lt_min hr₀ (by norm_num), p + 1, p.succ_pos, δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨hδM, hlog, hfin⟩ := hδ₀' δ hδ hδδ₀
  set δ' := δ / M
  have hδ' : 0 < δ' := div_pos hδ hM0
  have hδ1 : δ < 1 := by
    have : 1 < 1 / δ := (Real.log_pos_iff (by positivity)).1 hlog
    rwa [lt_div_iff₀ hδ, one_mul] at this
  have hδ'1 : δ' < 1 := (div_le_self hδ.le hM1).trans_lt hδ1
  set η' := δ' / Real.log (1 / δ') ^ p
  filter_upwards [hC₁, hCg, hCm,
    eventually_mul_rpow_neg_half_le_div_log_pow 1 hρ₀ k₀ p hδ' hδ'1,
    eventually_mul_rpow_neg_half_le_div_log_pow (Cm * (M + KQ) * 4 / cA) hρ₀ k₀ p hδ' hδ'1]
    with k hk₁ hkg hkm hev hev₂ x s hs
  replace hev₂ := hev₂.1
  obtain ⟨hev₁, hk, hk6, hkρ⟩ := hev
  set q₀ := (fun y ↦ D.reading k x s y / peakFunction k y) ∘ e
  have hq₀ := hk₁ x s hs
  set f : EuclideanSpace ℂ ι → ℂ := (M⁻¹ : ℂ) • q₀
  -- The hypotheses of the local step for `f`.
  have hf : ∀ z ∈ ball (0 : EuclideanSpace ℂ ι) 1, ContDiffAt ℝ 3 f z ∧ jetNormAt ℝ 2 f z ≤ 1 := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hq₀ z (ball_subset_ball (by norm_num) hz)
    refine ⟨by simpa only [f, Pi.smul_def] using h1.const_smul (M⁻¹ : ℂ), ?_⟩
    rw [jetNormAt_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le,
      inv_mul_le_iff₀ hM0, mul_one]
    exact ((jetNormAt_mono q₀ z (by norm_num : 2 ≤ 3)).trans h2).trans hC₁M
  have hdf : ∀ z ∈ ball (0 : EuclideanSpace ℂ ι) 1, ∀ j,
      jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) z ≤ η' := by
    intro z hz j
    obtain ⟨-, -, h3⟩ := hq₀ z (ball_subset_ball (by norm_num) hz)
    have : (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) =
        (M⁻¹ : ℂ) • fun y ↦ conjWirtingerDeriv q₀ y (EuclideanSpace.single j 1) := by
      funext y
      simp only [f, conjWirtingerDeriv_const_smul, Pi.smul_apply, smul_apply]
    rw [this, jetNormAt_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    refine le_trans ?_ hev₁
    rw [inv_mul_le_iff₀ hM0, one_mul]
    exact (h3 j).trans (mul_le_mul_of_nonneg_right hC₁M (by positivity))
  obtain ⟨w', hw', hT⟩ := hloc δ' hδ' hδM f hf hdf
  set w : EuclideanSpace ℂ (ι ⊕ Sym2 ι) := (M : ℂ) • w'
  have hwδ : ‖w‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    calc M * ‖w'‖ ≤ M * δ' := by gcongr
      _ = δ := mul_div_cancel₀ δ hM0.ne'
  refine ⟨w, hwδ, fun z hz ↦ ?_⟩
  sorry

end RescaledUnitaryCharts

end SymplecticGeometry

end
