/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Cutoff
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality

/-!
# The correction of a section at a base point of a pencil

In Donaldson's construction of Lefschetz pencils, the two sections of a pair are changed near
each common zero `b` so that, read in the rescaled chart at `b`, each of them is exactly its
linear model times the Gaussian on a small ball. This file gives that change and its size.

For a section `u` of `PowerBundle P k`, let `ℓ = modelDel (D.reading k x u) 0` be the
complex-linear part, for `J₀`, of the derivative at the centre of its reading in the chart at
`x`, and `γ z = exp (-‖z‖ ^ 2 / 4)` the Gaussian. The correction
`D.basePointCorrection k x r u` is the section extended by zero from
`chartCutoff r * (ℓ γ - D.reading k x u)`. Added to `u`, it makes the reading `ℓ γ` on the
closed ball of radius `r / 2`.

If `s` is asymptotically holomorphic and `b` is a zero of `s k`, then `g = ℓ γ - reading` vanishes
at `0`, its derivative at `0` is minus the `∂̄` reading of `s k` there, of size `O(k ^ (-1/2))`,
and its second derivative is bounded on the unit ball. So on the closed ball of radius `r ≤ 1` its
derivative is `O(r + k ^ (-1/2))` and its value `O(r * (r + k ^ (-1/2)))`, and the bound on
sections cut off at radius `r`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chartCutoff_mul_le`,
with `n = 1`) bounds the `1`-jet norm of the correction by `C * (r + k ^ (-1/2))` everywhere.
To bound the second derivative of `ℓ γ` uniformly in `ℓ`, it is written as `ℓ ∘ h` for the fixed
smooth map `h z = γ z • z`.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.basePointCorrection`: the correction at `x`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.reading_add_basePointCorrection_eqOn`: on the closed
  ball of radius `r / 2`, the corrected section reads as `ℓ γ`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`: at the zeros
  of an asymptotically holomorphic sequence, the correction has `1`-jet norm at most
  `C * (r + k ^ (-1/2))`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
-/

public section

open Metric TauCeti Bundle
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

/-- The **correction of a section `u` at a base point `x`**, at radius `r`: the section extended
by zero from `chartCutoff r * (ℓ γ - D.reading k x u)` in the chart at `x`, where
`ℓ = modelDel (D.reading k x u) 0` is the complex-linear part of the derivative of the reading
at the centre and `γ z = exp (-‖z‖ ^ 2 / 4)` is the Gaussian. -/
noncomputable def basePointCorrection (k : ℕ) (x : M) (r : ℝ) (u : Π y, PowerBundle P k y) :
    Π y, PowerBundle P k y :=
  D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) *
    (modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - D.reading k x u z)

theorem basePointCorrection_def (k : ℕ) (x : M) (r : ℝ) (u : Π y, PowerBundle P k y) :
    D.basePointCorrection k x r u = D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) *
      (modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - D.reading k x u z) :=
  (rfl)

/-- **The corrected section near the base point.** For `k₀ ≤ k` and `r / 2 < ρ₀ * √k`, on the
closed ball of radius `r / 2` the reading at `x` of `u + D.basePointCorrection k x r u` is
`ℓ γ`, for `ℓ = modelDel (D.reading k x u) 0` and the Gaussian `γ z = exp (-‖z‖ ^ 2 / 4)`. -/
theorem reading_add_basePointCorrection_eqOn {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ}
    (hrk : r / 2 < ρ₀ * √k) (u : Π y, PowerBundle P k y) :
    Set.EqOn (D.reading k x (u + D.basePointCorrection k x r u))
      (fun z ↦ modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ))
      (closedBall 0 (r / 2)) := by
  intro z hz
  rw [reading_add, Pi.add_apply, basePointCorrection_def,
    D.reading_sectionOfReading hk x _ (closedBall_subset_ball hrk hz),
    chartCutoff_eqOn_closedBall r hz]
  simp

/-- **The size of the correction at a base point.** Let `M` be a Hausdorff boundaryless manifold,
let `σ` be compatible with `J`, let `M` carry the metric `σ(·, J ·)`, and let `α` be a connection
form and `ρ₀ > 0`. For an asymptotically holomorphic sequence `s` there is a constant `C` such
that, for large `k`, at every zero `b` of `s k` and for `0 < r ≤ 1`, the correction
`D.basePointCorrection k b r (s k)` has `1`-jet norm at most `C * (r + k ^ (-1/2))` at every
point. -/
theorem exists_jetNorm_basePointCorrection_le [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ y : M, D.jetNorm k 1 (D.basePointCorrection k b r (s k)) y ≤
        C * (r + (k : ℝ) ^ (-1 / 2 : ℝ)) := by
  rw [isAsymptoticallyHolomorphic_def] at hs
  obtain ⟨B, hB⟩ := hs.2 2
  obtain ⟨B', hB'⟩ := D.exists_forall_jetNormAt_le_of_forall_jetNorm_le hg hJ hα hρ₀ 1 B
  obtain ⟨C₁, -, hC₁⟩ :=
    D.exists_jetNorm_sectionOfReading_chartCutoff_mul_le hg hJ hα hρ₀ 1
  set h : StdSpace ι → StdSpace ι := fun z ↦ Real.exp (-‖z‖ ^ 2 / 4) • z with hh
  have hhs : ContDiff ℝ 2 h := contDiff_gaussian.smul contDiff_id
  -- The derivative of `h` at `0` is the identity, since `γ 0 = 1`.
  have hdh0 : fderiv ℝ h 0 = ContinuousLinearMap.id ℝ (StdSpace ι) := by
    have hγ : DifferentiableAt ℝ (fun z : StdSpace ι ↦ Real.exp (-‖z‖ ^ 2 / 4)) 0 :=
      (contDiff_gaussian (n := 1)).differentiable one_ne_zero 0
    refine (hγ.hasFDerivAt.smul (hasFDerivAt_id (0 : StdSpace ι))).fderiv.trans ?_
    have h1 : Real.exp (-‖(0 : StdSpace ι)‖ ^ 2 / 4) = 1 := by simp
    rw [h1, one_smul, id_eq]
    ext v : 1
    simp
  obtain ⟨K, hK0, hK⟩ := exists_jetNormAt_le_of_isCompact (𝕜 := ℝ) hhs
    (isCompact_closedBall (0 : StdSpace ι) 1)
  set B₀ := max B' 0
  refine ⟨C₁ * (2 * B₀ * (K + 1)), ?_⟩
  filter_upwards [hs.1, hB, hB', hC₁, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ge_atTop 1] with k hsk hBk hB'k hC₁k hk hk1
  intro b hb r hr hr1 y
  set R := D.reading k b (s k)
  set ℓ := modelDel R 0
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by norm_num)
  -- The bounds on the readings in the chart at `b`, on the ball of radius `11 / 10`.
  have hloc := hB'k (s k) (fun y ↦ ⟨((hsk y).1).of_le (by simp), ((hsk y).2).of_le (by simp)⟩)
    (fun y ↦ ⟨(hBk y).1,
      (hBk y).2.trans' (by
        rw [dbarJetNorm_def, dbarJetNorm_def]; exact jetNormAt_mono _ _ (by norm_num))⟩) b
  have hball : closedBall (0 : StdSpace ι) r ⊆ ball 0 (11 / 10) :=
    closedBall_subset_ball (by linarith)
  have hR (z : StdSpace ι) (hz : z ∈ closedBall 0 r) :
      ContDiffAt ℝ 2 R z ∧ jetNormAt ℝ 2 R z ≤ B₀ :=
    ⟨(hloc z (hball hz)).1, (hloc z (hball hz)).2.1.trans (le_max_left _ _)⟩
  have h0r : (0 : StdSpace ι) ∈ closedBall 0 r := mem_closedBall_self hr.le
  -- The `∂̄` reading at the centre is `O(k ^ (-1/2))`.
  have hdbar : ‖modelDbar R 0‖ ≤ B₀ * δ := by
    rw [← D.dbarReading_zero_eq_modelDbar hk]
    exact (norm_le_jetNormAt 1 _ _).trans ((hloc 0 (hball h0r)).2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0))
  have hR0 : fderiv ℝ R 0 = ℓ + modelDbar R 0 := by
    rw [← modelConnection_zero_eq_fderiv, modelDel_add_modelDbar]
  have hℓ : ‖ℓ‖ ≤ 2 * B₀ := by
    have h1 : ‖fderiv ℝ R 0‖ ≤ B₀ := (norm_fderiv_le_jetNormAt one_le_two R 0).trans (hR 0 h0r).2
    have h2 : ℓ = fderiv ℝ R 0 - modelDbar R 0 := by rw [hR0]; abel
    rw [h2]
    have : B₀ * δ ≤ B₀ := mul_le_of_le_one_right (le_max_right _ _) hδ1
    linarith [norm_sub_le (fderiv ℝ R 0) (modelDbar R 0)]
  -- The function cut off is `ℓ ∘ h - R`.
  set g : StdSpace ι → ℂ := fun z ↦ ℓ z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - R z with hgdef
  have hg_eq : g = ⇑ℓ ∘ h - R := by
    ext z
    simp [hgdef, hh, map_smul, Complex.real_smul, mul_comm]
  have hg2 (z : StdSpace ι) (hz : z ∈ closedBall 0 r) : ContDiffAt ℝ 2 g z := by
    rw [hg_eq]
    exact (ℓ.contDiff.comp hhs).contDiffAt.sub (hR z hz).1
  have hb0 : R 0 = 0 := by
    rw [reading_eq_zero_iff, D.chart_symm_zero hk b]
    exact hb
  have hg0 : g 0 = 0 := by simp [hgdef, hb0]
  have hdg0 : fderiv ℝ g 0 = -modelDbar R 0 := by
    have hR0d : DifferentiableAt ℝ R 0 :=
      (hR 0 h0r).1.differentiableAt (by norm_num)
    rw [hg_eq, fderiv_sub ((ℓ.differentiableAt).comp 0 (hhs.differentiable two_ne_zero 0)) hR0d,
      fderiv_comp 0 ℓ.differentiableAt (hhs.differentiable two_ne_zero 0),
      ContinuousLinearMap.fderiv, hdh0, hR0]
    simp
  -- The second derivative of `g` is at most `2 * B₀ * K + B₀` on the closed ball.
  set M₂ := 2 * B₀ * K + B₀
  have hd2 (z : StdSpace ι) (hz : z ∈ closedBall 0 r) : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M₂ := by
    refine (norm_fderiv_fderiv_le_jetNormAt le_rfl g z).trans ?_
    rw [hg_eq]
    refine (jetNormAt_sub_le (ℓ.contDiff.comp hhs).contDiffAt (hR z hz).1).trans ?_
    have hzK : jetNormAt ℝ 2 h z ≤ K := hK z (closedBall_subset_closedBall hr1 hz)
    have := jetNormAt_comp_left_le ℓ (r := 2) hhs.contDiffAt (z := z)
    have : ‖ℓ‖ * jetNormAt ℝ 2 h z ≤ 2 * B₀ * K :=
      mul_le_mul hℓ hzK (jetNormAt_nonneg _ _ _) (by positivity)
    linarith [(hR z hz).2]
  -- So on the closed ball the derivative of `g` is at most `A` and `g` at most `A * r`.
  set A := 2 * B₀ * (K + 1) * (r + δ)
  have hdg (z : StdSpace ι) (hz : z ∈ closedBall 0 r) : ‖fderiv ℝ g z‖ ≤ A := by
    have hmv := (convex_closedBall (0 : StdSpace ι) r).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ g) (fun w hw ↦
        ((hg2 w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hd2 h0r hz
    rw [sub_zero] at hmv
    have hz' : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
    have hB₀ : 0 ≤ B₀ := le_max_right _ _
    calc ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ g 0‖ + ‖fderiv ℝ g z - fderiv ℝ g 0‖ := norm_le_insert' _ _
      _ ≤ B₀ * δ + M₂ * ‖z‖ := by
          exact add_le_add (by rw [hdg0, norm_neg]; exact hdbar) hmv
      _ ≤ B₀ * δ + M₂ * r := by gcongr
      _ ≤ A := by
          simp only [A, M₂]
          nlinarith [mul_nonneg hB₀ hδ0, mul_nonneg (mul_nonneg hB₀ hK0) hδ0,
            mul_nonneg hB₀ hr.le]
  have hgv (z : StdSpace ι) (hz : z ∈ closedBall 0 r) : ‖g z‖ ≤ A * r := by
    have hmv := (convex_closedBall (0 : StdSpace ι) r).norm_image_sub_le_of_norm_fderiv_le
      (f := g) (fun w hw ↦ (hg2 w hw).differentiableAt (by norm_num)) hdg h0r hz
    rw [sub_zero, hg0, sub_zero] at hmv
    have hA : 0 ≤ A := (norm_nonneg _).trans (hdg 0 h0r)
    exact hmv.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hA)
  have hcut := hC₁k b (A := A) (g := g) hr hr1 (fun z hz ↦ (hg2 z hz).of_le (by norm_num))
    (fun z hz j hj ↦ by
      interval_cases j
      · simpa using hgv z hz
      · simpa [norm_iteratedFDeriv_one] using hdg z hz) y
  rw [basePointCorrection_def]
  calc _ ≤ C₁ * A := hcut
    _ = C₁ * (2 * B₀ * (K + 1)) * (r + δ) := by ring

end RescaledUnitaryCharts

end SymplecticGeometry

end
