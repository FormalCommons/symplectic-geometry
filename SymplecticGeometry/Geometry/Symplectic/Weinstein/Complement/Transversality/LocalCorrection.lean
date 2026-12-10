/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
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
which gives `w'`; then `w = M • w'`. Near the points of the unit ball, the reading of
`s - D.quadraticPeakSection k x w` divided by the Gaussian is the quotient minus
`quadraticPerturbation w`
(`RescaledUnitaryCharts.reading_sub_quadraticPeakSection_div_gaussian_eventuallyEq`, with the
smoothness and the jet bound of that quotient that follow from it), so the reading of
`∂ (s - D.quadraticPeakSection k x w)` is, up to an error of size `O(k ^ (-1/2))` in `C¹`
(`RescaledUnitaryCharts.delReading_mul_gaussian`), the Gaussian times `M` times the real
transverse map given by the local step. Multiplying by this factor
(`IsRealTransverseOn.smul_of_le_abs`) and adding the error (`IsRealTransverseOn.add_of_norm_le`)
keep real transversality up to a constant, and
`RescaledUnitaryCharts.exists_le_delTransversalityQuantity_of_isRealTransverseOn` turns it into a
lower bound on the transversality quantity. The constants are absorbed into one more power of
`log (1 / δ)` by `SymplecticGeometry.exists_pos_forall_mul_div_log_pow_le`.

This is the local step of Giroux's Lemma 14 [Giroux2017, Section B], carried to the manifold,
with one difference: Giroux corrects by the linear peak sections only, while this theorem
subtracts a quadratic peak section, which has degree-two terms too, and so applies the estimate
for quadratic perturbations rather than linear ones. For the real estimate of that step Giroux
appeals to the quantitative Sard theorem of [Donaldson1999, Section 5] in its real form, due to
J.-P. Mohsen (arXiv:1307.0837, Section 6). The library proves that estimate by its own algebraic
route instead of by Mohsen's argument, in `GaussianDel/Transverse.lean`, which rests on the real
bound of `Analysis/InnerProductSpace/Avoidance.lean`. The peak sections that carry the correction
to the manifold follow [Donaldson1996].

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999], Section 5
* J.-P. Mohsen, *Transversalité quantitative en géométrie symplectique : sous-variétés et
  hypersurfaces*, arXiv:1307.0837, Section 6
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric

namespace SymplecticGeometry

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

/-- A step of `exists_local_correction_del`: multiplication by the Gaussian and by `Mc`. If
`gaussianDel (1 / 2)` of `Mc⁻¹ • q₀ - quadraticPerturbation w'` is real transverse to `0` at
`e⁻¹ z`, for `e = complexToRealEuclideanIsometry ι`, then the Gaussian times `gaussianDel (1 / 2)`
of `q₀ - quadraticPerturbation (Mc • w')`, read through `e`, is real transverse to `0` at `z`, with
the constant of `IsRealTransverseOn.smul_of_le_abs` for the factor `Mc * exp (-‖·‖ ^ 2 / 4)`. -/
private theorem isRealTransverseOn_gaussian_smul_gaussianDel {q₀ : EuclideanSpace ℂ ι → ℂ}
    {w' : EuclideanSpace ℂ (ι ⊕ Sym2 ι)} {Mc LG η : ℝ} (hM : 0 < Mc) {z : StdSpace ι}
    (hz : ‖z‖ ≤ 1) (hLG : jetNormAt ℝ 1 (fun y : StdSpace ι ↦ Real.exp (-‖y‖ ^ 2 / 4)) z ≤ LG)
    (hq₀ : ContDiffAt ℝ 2 q₀ ((complexToRealEuclideanIsometry ι).symm z))
    (hT : IsRealTransverseOn η (gaussianDel (1 / 2)
      (fun v ↦ ((Mc⁻¹ : ℂ) • q₀) v - quadraticPerturbation w' v))
        {(complexToRealEuclideanIsometry ι).symm z}) :
    IsRealTransverseOn ((Mc * Real.exp (-1 / 4)) ^ 2 / (Mc * Real.exp (-1 / 4) + Mc * LG) * η)
      (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) • gaussianDel (1 / 2)
        (fun v ↦ q₀ v - quadraticPerturbation ((Mc : ℂ) • w') v)
        ((complexToRealEuclideanIsometry ι).symm y)) {z} := by
  set e := complexToRealEuclideanIsometry ι
  set F := gaussianDel (1 / 2) (fun v ↦ ((Mc⁻¹ : ℂ) • q₀) v - quadraticPerturbation w' v)
  have h1 : IsRealTransverseOn η (F ∘ e.symm) {z} :=
    (hT.comp_linearIsometryEquiv e.symm).mono (Set.singleton_subset_iff.2 rfl)
  have hgd : DifferentiableAt ℝ (fun y : StdSpace ι ↦ Real.exp (-‖y‖ ^ 2 / 4)) z :=
    (contDiff_gaussian (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hFd : DifferentiableAt ℝ (F ∘ e.symm) z := by
    have hf : ContDiffAt ℝ (1 + 1) (fun v ↦ ((Mc⁻¹ : ℂ) • q₀) v - quadraticPerturbation w' v)
        (e.symm z) :=
      (hq₀.const_smul (Mc⁻¹ : ℂ)).sub
        ((contDiff_quadraticPerturbation w').restrict_scalars ℝ).contDiffAt
    exact ((contDiffAt_gaussianDel (1 / 2) hf).comp z
      e.symm.contDiff.contDiffAt).differentiableAt one_ne_zero
  have h2 := h1.smul_of_le_abs (g := fun y ↦ Mc * Real.exp (-‖y‖ ^ 2 / 4))
    (m := Mc * Real.exp (-1 / 4)) (L := Mc * LG) (by positivity)
    (fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy]; exact (differentiableAt_const _).mul hgd)
    (fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy]; exact hFd)
    (fun y hy ↦ by
      rw [Set.mem_singleton_iff.1 hy, abs_of_pos (by positivity)]
      gcongr
      nlinarith [norm_nonneg z])
    (fun y hy ↦ by
      rw [Set.mem_singleton_iff.1 hy, fderiv_const_mul hgd, norm_smul, Real.norm_of_nonneg hM.le]
      exact mul_le_mul_of_nonneg_left ((norm_fderiv_le_jetNormAt le_rfl _ z).trans hLG) hM.le)
  convert h2 using 2 with y
  have hfun : (fun v ↦ q₀ v - quadraticPerturbation ((Mc : ℂ) • w') v) =
      (Mc : ℂ) • fun v ↦ ((Mc⁻¹ : ℂ) • q₀) v - quadraticPerturbation w' v := by
    funext v
    have hM' : (Mc : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [quadraticPerturbation_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hM', one_mul]
  rw [hfun, gaussianDel_smul, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul, mul_comm,
    Function.comp_apply]

/-- A step of `exists_local_correction_del`: the error term of `delReading_mul_gaussian`. Let
`q₀` agree, read through `e = complexToRealEuclideanIsometry ι`, with the reading of `s` divided by
the cut-off Gaussian on the open unit ball, and be `C³` at `e⁻¹ z`. If the Gaussian times
`gaussianDel (1 / 2)` of `q₀ - quadraticPerturbation w`, read through `e`, is real transverse to
`0` at `z` with constant `η`, and `Cm * k ^ (-1/2)` times a bound `KQ` on the `2`-jets is at most
`η / 4`, then the reading of `s - D.quadraticPeakSection k x w` is `C²` at `z`, and the reading of
its `∂` is the sum of a map `u`, real transverse to `0` at `z` with constant `η` and
differentiable there, and a map `t`, differentiable at `z` with `1`-jet norm at most `η / 4`
there. -/
private theorem exists_delReading_sub_quadraticPeakSection_eq_add
    {Cm KQ η : ℝ} (hCm0 : 0 ≤ Cm) {k : ℕ} (hk : k₀ ≤ k) (hk6 : 1 < (k : ℝ) ^ (1 / 6 : ℝ))
    (hkρ : 1 < ρ₀ * √k)
    (hCm : ∀ (x : M) (s : Π y, PowerBundle P k y) (q : StdSpace ι → ℂ),
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s y = q y * Real.exp (-‖y‖ ^ 2 / 4)) →
      ∀ z ∈ ball (0 : StdSpace ι) 2, ContDiffAt ℝ 2 q z →
        jetNormAt ℝ 1 (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
            gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
              ((complexToRealEuclideanIsometry ι).symm w)) z ≤
          Cm * (k : ℝ) ^ (-1 / 2 : ℝ) * jetNormAt ℝ 2 q z)
    {x : M} {s : Π y, PowerBundle P k y} {w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)}
    {q₀ : EuclideanSpace ℂ ι → ℂ} {z : StdSpace ι} (hz : ‖z‖ ≤ 1 / 2)
    (hq₀ : ∀ y : StdSpace ι, ‖y‖ < 1 →
      q₀ ((complexToRealEuclideanIsometry ι).symm y) = D.reading k x s y / peakFunction k y)
    (hq₀C : ContDiffAt ℝ 3 q₀ ((complexToRealEuclideanIsometry ι).symm z))
    (hKQ : jetNormAt ℝ 2 q₀ ((complexToRealEuclideanIsometry ι).symm z) +
      jetNormAt ℝ 2 (quadraticPerturbation w) ((complexToRealEuclideanIsometry ι).symm z) ≤ KQ)
    (hT : IsRealTransverseOn η (fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) •
      gaussianDel (1 / 2) (fun v ↦ q₀ v - quadraticPerturbation w v)
        ((complexToRealEuclideanIsometry ι).symm y)) {z})
    (hev : Cm * (k : ℝ) ^ (-1 / 2 : ℝ) * KQ ≤ η / 4) :
    ContDiffAt ℝ 2 (D.reading k x (s - D.quadraticPeakSection k x w)) z ∧
      ∃ u t : StdSpace ι → EuclideanSpace ℂ ι,
        u + t = D.delReading k x (s - D.quadraticPeakSection k x w) ∧
        IsRealTransverseOn η u {z} ∧ DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ t z ∧
        jetNormAt ℝ 1 t z ≤ η / 4 := by
  set e := complexToRealEuclideanIsometry ι
  set Q := D.quadraticPeakSection k x w
  have hG0 : ∀ y : StdSpace ι, (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) ≠ 0 := fun y ↦
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  -- The reading of `s - Q` divided by the Gaussian.
  obtain ⟨q, hq⟩ : ∃ q : StdSpace ι → ℂ,
      q = fun y ↦ D.reading k x (s - Q) y / (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := ⟨_, rfl⟩
  have hsq : ∀ y ∈ ball (0 : StdSpace ι) 2,
      D.reading k x (s - Q) y = q y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := fun y _ ↦ by
    rw [hq, div_mul_cancel₀ _ (hG0 y)]
  have hz1' : z ∈ ball (0 : StdSpace ι) 1 := mem_ball_zero_iff.2 (by linarith)
  have hzρ : ‖z‖ < ρ₀ * √k := by linarith
  obtain ⟨-, -, hzt⟩ := D.mem_ball_and_mem_chart_target_of_norm_lt le_rfl hk x hzρ
  have hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ) := by linarith
  -- Near `e⁻¹ z`, the reading of `s` divided by the cut-off Gaussian, read through `e`, is `q₀`.
  have hg₀ : (fun y ↦ D.reading k x s y / peakFunction k y) ∘ e =ᶠ[𝓝 (e.symm z)] q₀ := by
    have hm : e (e.symm z) ∈ ball (0 : StdSpace ι) 1 := by rwa [e.apply_symm_apply]
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)]
      with v hv
    rw [Function.comp_apply, ← hq₀ (e v) (mem_ball_zero_iff.1 hv), e.symm_apply_apply]
  have hgC : ContDiffAt ℝ 3 ((fun y ↦ D.reading k x s y / peakFunction k y) ∘ e) (e.symm z) :=
    hq₀C.congr_of_eventuallyEq hg₀
  -- Near `z`, `q` is `q₀ - quadraticPerturbation w`, read through `e`.
  have hqz : q =ᶠ[𝓝 z] fun y ↦ q₀ (e.symm y) - quadraticPerturbation w (e.symm y) := by
    filter_upwards [D.reading_sub_quadraticPeakSection_div_gaussian_eventuallyEq hk x s w hzρ hz6,
      isOpen_ball.mem_nhds hz1'] with y hy hy1
    rw [← hq₀ y (mem_ball_zero_iff.1 hy1)] at hy
    rw [hq]
    exact hy
  have hqp : ContDiff ℝ 2 (quadraticPerturbation w) :=
    (contDiff_quadraticPerturbation w).restrict_scalars ℝ
  have hq2 : ContDiffAt ℝ 2 q z := hq ▸
    D.contDiffAt_reading_sub_quadraticPeakSection_div_gaussian hk x s w hzρ hz6
      (hgC.of_le (by norm_num))
  -- The `2`-jet of `q` at `z` is at most `KQ`.
  have hqJ : jetNormAt ℝ 2 q z ≤ KQ := by
    rw [hq]
    refine (D.jetNormAt_reading_sub_quadraticPeakSection_div_gaussian_le hk x s w hzρ hz6
      (hgC.of_le (by norm_num))).trans ?_
    rwa [jetNormAt_congr_of_eventuallyEq 2 hg₀]
  -- The reading of `s - Q` is `C²` at `z`.
  have hsQ2 : ContDiffAt ℝ 2 (D.reading k x (s - Q)) z :=
    D.contDiffAt_reading_sub_quadraticPeakSection hk x s w hzρ hz6 (hgC.of_le (by norm_num))
  refine ⟨hsQ2, ?_⟩
  -- The main term `u` and the error `t`.
  obtain ⟨u, hu_def⟩ : ∃ u : StdSpace ι → EuclideanSpace ℂ ι,
      u = fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) • gaussianDel (1 / 2) (q ∘ e) (e.symm y) :=
    ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : StdSpace ι → EuclideanSpace ℂ ι,
      t = fun y ↦ D.delReading k x (s - Q) y -
        (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) • gaussianDel (1 / 2) (q ∘ e) (e.symm y) := ⟨_, rfl⟩
  have hut : u + t = D.delReading k x (s - Q) := by
    funext y
    rw [hu_def, ht_def, Pi.add_apply, add_sub_cancel]
  -- Near `z`, `u` is the map of `hT`.
  have hqe : q ∘ e =ᶠ[𝓝 (e.symm z)] fun v ↦ q₀ v - quadraticPerturbation w v := by
    have := hqz.comp_tendsto (e.continuous.tendsto' (e.symm z) z (by simp))
    filter_upwards [this] with v hv
    simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at hv ⊢
    exact hv
  have hu : u =ᶠ[𝓝 z] fun y ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) •
      gaussianDel (1 / 2) (fun v ↦ q₀ v - quadraticPerturbation w v) (e.symm y) := by
    filter_upwards [(e.symm.continuous.tendsto z).eventually hqe.eventuallyEq_nhds] with y hy
    rw [hu_def]
    dsimp only
    rw [(hy.gaussianDel (1 / 2)).eq_of_nhds]
  have hTu : IsRealTransverseOn η u {z} :=
    hT.congr fun z' hz' ↦ by rw [Set.mem_singleton_iff.1 hz']; exact hu
  have hud : DifferentiableAt ℝ u z := by
    refine (hu.differentiableAt_iff).2 ?_
    have hf : ContDiffAt ℝ (1 + 1) (fun v ↦ q₀ v - quadraticPerturbation w v) (e.symm z) :=
      (hq₀C.of_le (by norm_num)).sub hqp.contDiffAt
    exact ((contDiff_ofReal_gaussian (n := 1)).contDiffAt.smul ((contDiffAt_gaussianDel
      (1 / 2) hf).comp z e.symm.contDiff.contDiffAt)).differentiableAt one_ne_zero
  have hDd : DifferentiableAt ℝ (D.delReading k x (s - Q)) z :=
    (D.contDiffAt_delReading (n := 1) hzt hsQ2).differentiableAt
      one_ne_zero
  have htd : DifferentiableAt ℝ t z := by
    rw [ht_def]
    rw [hu_def] at hud
    exact hDd.sub hud
  -- The error is at most `η / 4` in `C¹`.
  have htJ : jetNormAt ℝ 1 t z ≤ η / 4 := by
    rw [ht_def]
    exact (hCm x (s - Q) q hsq z (mem_ball_zero_iff.2 (by linarith)) hq2).trans
      ((mul_le_mul_of_nonneg_left hqJ (by positivity)).trans hev)
  exact ⟨u, t, hut, hTu, hud, htd, htJ⟩

/-- **The local correction for `∂ s`.** On a boundaryless manifold, let `α` be a connection form,
`J` compatible with `σ`, `ρ₀ > 0` and `ι` nonempty. There is a radius `r₁ > 0`, independent of
the bound, such that for every bound `B : ℝ` there are `p > 0` and `δ₀ > 0` such that for every
`0 < δ < δ₀`, for all large `k`, every centre `x` and every section
`s` of `PowerBundle P k` whose reading in the chart at `x` is `C³` with `3`-jet norm at most `B`,
and whose `∂̄` reading has `2`-jet norm at most `B * k ^ (-1/2)`, at every point of the ball of
radius `11 / 10`, some `w` with `‖w‖ ≤ δ` makes the transversality quantity of
`∂ (s - D.quadraticPeakSection k x w)` at least `δ / log (1 / δ) ^ p / 4` at every point
`(D.chart k x)⁻¹ z` with `‖z‖ ≤ r₁`. -/
theorem exists_local_correction_del [Nonempty ι] (hα : IsCircleConnectionForm α)
    (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) :
    ∃ r₁ > 0, ∀ B : ℝ, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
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
  obtain ⟨r₀, hr₀, p, -, δ₁, hδ₁, hloc⟩ := exists_isRealTransverseOn_gaussianDel_sub ι (1 / 2)
  set r₁ := min r₀ (1 / 2)
  refine ⟨r₁, lt_min hr₀ (by norm_num), fun B ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := D.exists_forall_jetNormAt_reading_div_peakFunction_comp_le hρ₀ B
  set M : ℝ := max C₁ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hC₁M : C₁ ≤ M := le_max_left _ _
  obtain ⟨Cg, hCg1, hCg⟩ := D.exists_le_delTransversalityQuantity_of_isRealTransverseOn hα hJ hρ₀
  obtain ⟨Cm, hCm0, hCm⟩ := D.delReading_mul_gaussian hρ₀
  obtain ⟨KQ, hKQ0, hKQ⟩ :=
    exists_jetNormAt_quadraticPerturbation_le (isCompact_closedBall (0 : EuclideanSpace ℂ ι) 1)
  obtain ⟨LG, hLG0, hLG⟩ := exists_jetNormAt_le_of_isCompact (r := 1)
    (contDiff_gaussian (E := StdSpace ι)) (isCompact_closedBall (0 : StdSpace ι) 1)
  set mG : ℝ := Real.exp (-1 / 4)
  -- The constant of real transversality after multiplication by `M * G`.
  set cA : ℝ := (M * mG) ^ 2 / (M * mG + M * LG)
  have hcA : 0 < cA := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_forall_mul_div_log_pow_le (c := cA / 2 / Cg) (C := 1 / 4)
    (by positivity) hδ₁ hM1 p
  refine ⟨p + 1, p.succ_pos, δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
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
  -- The constant estimate for the local step: the conjugate Wirtinger derivatives of `q₀` are
  -- at most `C₁ * k ^ (-1/2) ≤ M * k ^ (-1/2)` in `C²`, so those of `f` are at most
  -- `k ^ (-1/2)`, which is at most `η'` for large `k` (`hev₁`).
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
  have hz1 : ‖z‖ ≤ 1 / 2 := (mem_closedBall_zero_iff.1 hz).trans (min_le_right _ _)
  have hzr₀ : ‖z‖ ≤ r₀ := (mem_closedBall_zero_iff.1 hz).trans (min_le_left _ _)
  have hzu : ‖e.symm z‖ = ‖z‖ := e.symm.norm_map z
  have hez : e.symm z ∈ ball (0 : EuclideanSpace ℂ ι) (11 / 10) := by
    rw [mem_ball_zero_iff, hzu]
    linarith
  obtain ⟨hq₀C, hq₀J, -⟩ := hq₀ (e.symm z) hez
  have hzT : e.symm z ∈ closedBall (0 : EuclideanSpace ℂ ι) r₀ := by
    rw [mem_closedBall_zero_iff, hzu]
    exact hzr₀
  have hS := isRealTransverseOn_gaussian_smul_gaussianDel (q₀ := q₀) (w' := w') hM0 (z := z)
    (by linarith) (hLG z (mem_closedBall_zero_iff.2 (by linarith))) (hq₀C.of_le (by norm_num))
    (hT.mono (Set.singleton_subset_iff.2 hzT))
  -- The `2`-jets of `q₀` and of `quadraticPerturbation w` at `e⁻¹ z` add up to at most `M + KQ`.
  have hKQ' : jetNormAt ℝ 2 q₀ (e.symm z) +
      jetNormAt ℝ 2 (quadraticPerturbation w) (e.symm z) ≤ M + KQ := by
    refine add_le_add (((jetNormAt_mono q₀ _ (by norm_num : 2 ≤ 3)).trans hq₀J).trans hC₁M) ?_
    refine (hKQ w _ (by rw [mem_closedBall_zero_iff, hzu]; linarith)).trans ?_
    exact mul_le_of_le_one_right hKQ0 (hwδ.trans hδ1.le)
  -- The constant estimate for the error term of `delReading_mul_gaussian`: for large `k`
  -- (`hev₂`), `Cm * k ^ (-1/2)` times the bound `M + KQ` on the `2`-jets is at most a quarter
  -- of the transversality constant `cA * η'` of `hS`.
  have hev : Cm * (k : ℝ) ^ (-1 / 2 : ℝ) * (M + KQ) ≤ cA * η' / 4 := by
    calc Cm * (k : ℝ) ^ (-1 / 2 : ℝ) * (M + KQ)
        = cA / 4 * (Cm * (M + KQ) * 4 / cA * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
          field_simp
      _ ≤ cA / 4 * η' := by gcongr
      _ = cA * η' / 4 := by ring
  obtain ⟨hsQ2, u, t, hut, hTu, hud, htd, htJ⟩ :=
    D.exists_delReading_sub_quadraticPeakSection_eq_add hCm0 hk hk6 hkρ hkm hz1
      (x := x) (s := s) (q₀ := q₀)
      (fun y _ ↦ by simp only [q₀, e, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply])
      hq₀C hKQ' hS hev
  -- Adding the error `t` to `u` keeps real transversality at `z`, with half the constant.
  have h2 : IsRealTransverseOn (cA * η' / 2) (u + t) {z} := by
    refine hTu.add_of_norm_le ?_ ?_ ?_ ?_ <;> rintro y rfl
    exacts [hud, htd, (norm_le_jetNormAt (𝕜 := ℝ) 1 t y).trans htJ,
      (norm_fderiv_le_jetNormAt (𝕜 := ℝ) le_rfl t y).trans htJ]
  rw [hut] at h2
  refine le_trans ?_ (hkg x z (by linarith) _ hsQ2 _ h2)
  -- The choice of `δ₀` (`hfin`) absorbs the constants `cA / 2` and `Cg`, and the change from `δ`
  -- to `δ' = δ / M`, into one more power of `log (1 / δ)`.
  calc δ / Real.log (1 / δ) ^ (p + 1) / 4 = 1 / 4 * (δ / Real.log (1 / δ) ^ (p + 1)) := by ring
    _ ≤ cA / 2 / Cg * (δ / M) / Real.log (1 / (δ / M)) ^ p := hfin
    _ = cA * η' / 2 / Cg := by ring

end RescaledUnitaryCharts

end SymplecticGeometry

end
