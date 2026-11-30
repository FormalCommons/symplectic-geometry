/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Cutoff
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PencilMap
public import Mathlib.LinearAlgebra.Projectivization.Action
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Standard
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet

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
derivative is `O(r + k ^ (-1/2))` and its value `O(r * (r + k ^ (-1/2)))`
(`SymplecticGeometry.norm_fderiv_le_of_norm_iteratedFDeriv_two_le` and
`SymplecticGeometry.norm_sub_le_of_norm_iteratedFDeriv_two_le`), and the bound on
sections cut off at radius `r`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chartCutoff_mul_le`,
with `n = 1`) bounds the `1`-jet norm of the correction by `C * (r + k ^ (-1/2))` everywhere.
The derivative of `ℓ γ` at `0` comes from the Leibniz rule
`SymplecticGeometry.modelConnection_mul`. To bound the second derivative of `ℓ γ` uniformly in
`ℓ`, it is written as `ℓ ∘ h` for the fixed smooth map `h z = γ z • z`.

For a pair `s₀` that is uniformly transverse with constant `η`, the linear parts
`ℓⁱ = modelDel (D.reading k b sⁱ) 0` of its components at a common zero `b` are bounded below
together: `η * ‖v‖ ≤ ‖(ℓ⁰.prod ℓ¹) v‖`. Since `s₀ k b = 0`, uniform transversality bounds the
right inverses of the `(1,0)`-part of `s₀ k` at `b`, and at the centre of the chart this
`(1,0)`-part is `ℓ⁰.prod ℓ¹` read through the chart and the frame
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_inv_rightInverseNorm_pairOneZeroPart_le`);
as both sides have real dimension `4`, the bound on right inverses is a lower bound
(`ContinuousLinearMap.le_inv_rightInverseNorm_iff_forall_mul_norm_le`). So the pair of linear
parts, which is complex linear for `J₀`, is injective, and in the complex coordinates
`complexToRealEuclidean` it is a matrix `g : GL (Fin 2) ℂ`
(`SymplecticGeometry.exists_generalLinearGroup_smul_eq_apply_complexToRealEuclidean`).

The same Taylor bounds show that, on the closed unit ball, the reading of a component at a common
zero is `ℓ z * γ z` up to `C * (k ^ (-1/2) + ‖z‖) * ‖z‖`, and the corrected reading
`R + χ (ℓ γ - R)`, for `R` the reading, is `ℓ z * γ z` up to the same error, since `0 ≤ χ ≤ 1`.
As `γ ≥ 3 / 4` there and the pair of linear parts is bounded below by `η * ‖z‖`, neither pair
vanishes on the ball of radius `r ≤ c * η` off the centre, once `k ^ (-1/2)` is small. Fed to
`SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_chart_symm_mem`,
this separates the common zeros of `s₀ k` in the rescaled distance.

On the closed ball of radius `r / 2`, the two corrected readings at `z` are `γ z • (g • w)` for
`w = (complexToRealEuclidean (Fin 2)).symm z`, which is nonzero for `z ≠ 0` since `g` is
invertible. By `SymplecticGeometry.RescaledUnitaryCharts.pencilMap_chart_symm` the pencil map of
the corrected pair at `(D.chart k b).symm z` is the line through them, which is `g • [w]`
(Mathlib's `Projectivization.smul_mk`): near a base point the pencil is a linear model.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.basePointCorrection`: the correction at `x`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.reading_add_basePointCorrection_eqOn`: on the closed
  ball of radius `r / 2`, the corrected section reads as `ℓ γ`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`: at the zeros
  of an asymptotically holomorphic sequence, the correction has `1`-jet norm at most
  `C * (r + k ^ (-1/2))`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_modelDel_mul_gaussian_sub_reading_le`:
  at those zeros, the reading is `ℓ γ` up to `C * (k ^ (-1/2) + ‖z‖) * ‖z‖`.
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_mul_norm_le_norm_prod_modelDel_reading`:
  at the zeros of a uniformly transverse pair, the pair of linear parts is bounded below by `η`.
* `RescaledUnitaryCharts.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading`, in the
  namespace `SymplecticGeometry`:
  at those zeros, the pair of linear parts in complex coordinates is some `g : GL (Fin 2) ℂ`.
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_eq_zero_iff_of_mem_ball`: on the ball of
  radius `r ≤ c * η` in the chart at a common zero, the corrected pair, and `s₀ k` itself,
  vanish only at the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_eq_zero`: the
  common zeros of `s₀ k` are a uniform rescaled distance apart.
* `SymplecticGeometry.RescaledUnitaryCharts.pencilMap_basePointCorrection_chart_symm`: near a
  common zero, off it, the pencil map of the corrected pair is `z ↦ g • [w]` in the chart.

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

/-- `ℓ γ` is `ℓ ∘ h` for `h z = γ z • z`. -/
private theorem mul_gaussian_eq_comp (ℓ : StdSpace ι →L[ℝ] ℂ) :
    (fun z ↦ ℓ z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)) =
      ⇑ℓ ∘ fun z : StdSpace ι ↦ Real.exp (-‖z‖ ^ 2 / 4) • z := by
  ext z
  simp [map_smul, Complex.real_smul, mul_comm]

/-- The derivative at `0` of `ℓ γ - f`, for `ℓ = modelDel f 0`, is `-modelDbar f 0`. -/
private theorem fderiv_modelDel_mul_gaussian_sub_zero {f : StdSpace ι → ℂ}
    (hf : DifferentiableAt ℝ f 0) :
    fderiv ℝ (fun z ↦ modelDel f 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - f z) 0 =
      -modelDbar f 0 := by
  have hG : DifferentiableAt ℝ (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) 0 :=
    (contDiff_ofReal_gaussian (n := 1)).differentiable one_ne_zero 0
  rw [fderiv_fun_sub ((modelDel f 0).differentiableAt.fun_mul hG) hf,
    ← modelConnection_zero_eq_fderiv, modelConnection_mul (modelDel f 0).differentiableAt hG,
    ContinuousLinearMap.fderiv, ← modelConnection_zero_eq_fderiv f, ← modelDel_add_modelDbar f]
  ext v
  simp

/-- The `2`-jet norm of `ℓ γ - f` at `z` is at most `‖ℓ‖` times that of `h w = γ w • w`, plus that
of `f`. -/
private theorem jetNormAt_mul_gaussian_sub_le (ℓ : StdSpace ι →L[ℝ] ℂ) {f : StdSpace ι → ℂ}
    {z : StdSpace ι} (hf : ContDiffAt ℝ 2 f z) :
    jetNormAt ℝ 2 (fun w ↦ ℓ w * (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) - f w) z ≤
      ‖ℓ‖ * jetNormAt ℝ 2 (fun w : StdSpace ι ↦ Real.exp (-‖w‖ ^ 2 / 4) • w) z +
        jetNormAt ℝ 2 f z := by
  have hh : ContDiff ℝ 2 fun w : StdSpace ι ↦ Real.exp (-‖w‖ ^ 2 / 4) • w :=
    contDiff_gaussian.smul contDiff_id
  have hfun : (fun w ↦ ℓ w * (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) - f w) =
      (fun w ↦ ℓ w * (Real.exp (-‖w‖ ^ 2 / 4) : ℂ)) - f := (Pi.sub_def _ _).symm
  rw [hfun, mul_gaussian_eq_comp]
  exact (jetNormAt_sub_le (ℓ.contDiff.comp hh).contDiffAt hf).trans
    (add_le_add_left (jetNormAt_comp_left_le ℓ hh.contDiffAt) _)

/-- At the zeros of an asymptotically holomorphic sequence, for `k` large, `g = ℓ γ - reading`
is `C²` on the closed unit ball with second derivative at most `B`, vanishes at `0`, and has
derivative at most `B * k ^ (-1/2)` at `0`. -/
private theorem exists_bounds_modelDel_mul_gaussian_sub_reading [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 →
      (∀ z ∈ closedBall (0 : StdSpace ι) 1,
        ContDiffAt ℝ 2 (fun w ↦ modelDel (D.reading k b (s k)) 0 w *
          (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) - D.reading k b (s k) w) z ∧
        ‖iteratedFDeriv ℝ 2 (fun w ↦ modelDel (D.reading k b (s k)) 0 w *
          (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) - D.reading k b (s k) w) z‖ ≤ B) ∧
      modelDel (D.reading k b (s k)) 0 0 * (Real.exp (-‖(0 : StdSpace ι)‖ ^ 2 / 4) : ℂ) -
        D.reading k b (s k) 0 = 0 ∧
      ‖fderiv ℝ (fun w ↦ modelDel (D.reading k b (s k)) 0 w *
          (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) - D.reading k b (s k) w) 0‖ ≤
        B * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [isAsymptoticallyHolomorphic_def] at hs
  obtain ⟨B, hB⟩ := hs.2 2
  obtain ⟨B', hB'⟩ := D.exists_forall_jetNormAt_le_of_forall_jetNorm_le hg hJ hα hρ₀ 1 B
  have hh : ContDiff ℝ 2 fun z : StdSpace ι ↦ Real.exp (-‖z‖ ^ 2 / 4) • z :=
    contDiff_gaussian.smul contDiff_id
  obtain ⟨K, hK0, hK⟩ := exists_jetNormAt_le_of_isCompact (𝕜 := ℝ) hh
    (isCompact_closedBall (0 : StdSpace ι) 1)
  set B₀ := max B' 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  refine ⟨B₀ * K + B₀, by positivity, ?_⟩
  filter_upwards [hs.1, hB, hB', Filter.eventually_ge_atTop k₀] with k hsk hBk hB'k hk
  intro b hb
  set R := D.reading k b (s k)
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  -- The bounds on the readings in the chart at `b`, on the ball of radius `11 / 10`.
  have hloc := hB'k (s k) (fun y ↦ ⟨((hsk y).1).of_le (by simp), ((hsk y).2).of_le (by simp)⟩)
    (fun y ↦ ⟨(hBk y).1, (hBk y).2.trans' (D.dbarJetNorm_mono _ _ _ (by norm_num : 1 ≤ 2))⟩) b
  have hball : closedBall (0 : StdSpace ι) 1 ⊆ ball 0 (11 / 10) :=
    closedBall_subset_ball (by norm_num)
  have hR (z : StdSpace ι) (hz : z ∈ closedBall 0 1) :
      ContDiffAt ℝ 2 R z ∧ jetNormAt ℝ 2 R z ≤ B₀ :=
    ⟨(hloc z (hball hz)).1, (hloc z (hball hz)).2.1.trans (le_max_left _ _)⟩
  have h01 : (0 : StdSpace ι) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hℓ : ‖modelDel R 0‖ ≤ B₀ :=
    ((norm_modelDel_le R 0).trans_eq (by rw [modelConnection_zero_eq_fderiv])).trans
      ((norm_fderiv_le_jetNormAt one_le_two R 0).trans (hR 0 h01).2)
  refine ⟨fun z hz ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have := ((modelDel R 0).contDiff.comp hh).contDiffAt.sub (hR z hz).1
    rwa [← mul_gaussian_eq_comp] at this
  · -- The second derivative of `g` is at most `B₀ * K + B₀` on the closed ball.
    exact (norm_iteratedFDeriv_le_jetNormAt le_rfl _ z).trans
      ((jetNormAt_mul_gaussian_sub_le _ (hR z hz).1).trans (add_le_add
        (mul_le_mul hℓ (hK z hz) (jetNormAt_nonneg _ _ _) hB₀) (hR z hz).2))
  · simp [show R 0 = 0 by rw [reading_eq_zero_iff, D.chart_symm_zero hk b]; exact hb]
  · rw [fderiv_modelDel_mul_gaussian_sub_zero ((hR 0 h01).1.differentiableAt two_ne_zero),
      norm_neg, ← D.dbarReading_zero_eq_modelDbar hk]
    refine (norm_le_jetNormAt 1 _ _).trans ((hloc 0 (hball h01)).2.2.trans
      ((mul_le_mul_of_nonneg_right (le_max_left B' 0) hδ0).trans ?_))
    nlinarith [mul_nonneg (mul_nonneg hB₀ hK0) hδ0]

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
  obtain ⟨B, -, hB⟩ := D.exists_bounds_modelDel_mul_gaussian_sub_reading hg hJ hα hρ₀ hs
  obtain ⟨C₁, -, hC₁⟩ :=
    D.exists_jetNorm_sectionOfReading_chartCutoff_mul_le hg hJ hα hρ₀ 1
  refine ⟨C₁ * B, ?_⟩
  filter_upwards [hB, hC₁] with k hBk hC₁k
  intro b hb r hr hr1 y
  obtain ⟨hd2, hg0, hdg0⟩ := hBk b hb
  have hsub : closedBall (0 : StdSpace ι) r ⊆ closedBall 0 1 := closedBall_subset_closedBall hr1
  have hg2 (z) (hz : z ∈ closedBall (0 : StdSpace ι) r) := (hd2 z (hsub hz)).1
  have hd2' (z) (hz : z ∈ closedBall (0 : StdSpace ι) r) := (hd2 z (hsub hz)).2
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hcut := hC₁k b (A := B * δ + B * r) hr hr1 (fun z hz ↦ (hg2 z hz).of_le (by norm_num))
    (fun z hz j hj ↦ by
      interval_cases j
      · have := norm_sub_le_of_norm_iteratedFDeriv_two_le hg2 hdg0 hd2' hz
        rw [hg0, sub_zero] at this
        simpa using this
      · simpa [norm_iteratedFDeriv_one] using
          norm_fderiv_le_of_norm_iteratedFDeriv_two_le hg2 hdg0 hd2' hz) y
  rw [basePointCorrection_def]
  refine hcut.trans (le_of_eq ?_)
  ring

/-- **The linear model of a section at a zero.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`, there is a
constant `C` such that, for large `k`, at every zero `b` of `s k` and every `z` with `‖z‖ ≤ 1`,
the reading of `s k` at `b` differs from `ℓ z * γ z` by at most
`C * (k ^ (-1/2) + ‖z‖) * ‖z‖`, for `ℓ = modelDel (D.reading k b (s k)) 0` and the Gaussian
`γ z = exp (-‖z‖ ^ 2 / 4)`. -/
theorem exists_norm_modelDel_mul_gaussian_sub_reading_le [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ z : StdSpace ι,
      ‖z‖ ≤ 1 → ‖modelDel (D.reading k b (s k)) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) -
        D.reading k b (s k) z‖ ≤ C * ((k : ℝ) ^ (-1 / 2 : ℝ) + ‖z‖) * ‖z‖ := by
  obtain ⟨B, hB0, hB⟩ := D.exists_bounds_modelDel_mul_gaussian_sub_reading hg hJ hα hρ₀ hs
  refine ⟨B, hB0, ?_⟩
  filter_upwards [hB] with k hBk b hb z hz
  obtain ⟨hd2, hg0, hdg0⟩ := hBk b hb
  have hsub : closedBall (0 : StdSpace ι) ‖z‖ ⊆ closedBall 0 1 := closedBall_subset_closedBall hz
  have := norm_sub_le_of_norm_iteratedFDeriv_two_le (fun w hw ↦ (hd2 w (hsub hw)).1) hdg0
    (fun w hw ↦ (hd2 w (hsub hw)).2) (mem_closedBall_zero_iff.2 le_rfl)
  rw [hg0, sub_zero] at this
  exact this.trans_eq (by ring)

/-- **The linear parts at a base point are bounded below.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `α` a connection form, `D` rescaled unitary charts with `ι = Fin 2` and
`ρ₀ > 0`. Let the pair `s₀` be uniformly transverse with constant `η`, and let the readings of
its components be differentiable at the centre of every chart for `k` large. Then for `k` large,
at every zero `b` of `s₀ k`, the pair `ℓ⁰.prod ℓ¹` of the linear parts
`ℓⁱ = modelDel (D.reading k b sⁱ) 0` satisfies `η * ‖v‖ ≤ ‖(ℓ⁰.prod ℓ¹) v‖` for every `v`. -/
theorem eventually_mul_norm_le_norm_prod_modelDel_reading [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : ∀ᶠ k in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s₀ k y).1) 0)
    (hs₂ : ∀ᶠ k in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s₀ k y).2) 0) :
    ∀ᶠ k in Filter.atTop, ∀ b : M, s₀ k b = 0 → ∀ v : StdSpace (Fin 2),
      η * ‖v‖ ≤ ‖(modelDel (D.reading k b fun y ↦ (s₀ k y).1) 0).prod
        (modelDel (D.reading k b fun y ↦ (s₀ k y).2) 0) v‖ := by
  filter_upwards [isUniformlyTransversePair_def.1 hs, hs₁, hs₂, Filter.eventually_ge_atTop k₀]
    with k hk hk₁ hk₂ hk₀ b hb
  -- At a zero, condition 1 of uniform transversality bounds the right inverses of the
  -- `(1,0)`-part, hence those of the linear parts.
  have hq := hk b
  rw [pairTransversalityQuantity_eq_max, hb, norm_zero, max_eq_right (mul_nonneg (by positivity)
    (inv_nonneg.2 (ContinuousLinearMap.rightInverseNorm_nonneg _)))] at hq
  refine (ContinuousLinearMap.le_inv_rightInverseNorm_iff_forall_mul_norm_le ?_).1
    (hq.trans (D.rpow_mul_inv_rightInverseNorm_pairOneZeroPart_le hg hα hρ₀ hk₀
      (hk₁ b) (hk₂ b)))
  simp

/-- **The pencil's linear model at a base point.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.eventually_mul_norm_le_norm_prod_modelDel_reading`, for
`η > 0`: for `k` large, at every zero `b` of `s₀ k`, the pair of linear parts
`ℓⁱ = modelDel (D.reading k b sⁱ) 0`, read in the complex coordinates `complexToRealEuclidean`, is
an invertible complex matrix: some `g : GL (Fin 2) ℂ` has `g • w = ![ℓ⁰ w', ℓ¹ w']` for
`w' = complexToRealEuclidean (Fin 2) w`. -/
theorem eventually_exists_generalLinearGroup_smul_eq_modelDel_reading [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : ∀ᶠ k in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s₀ k y).1) 0)
    (hs₂ : ∀ᶠ k in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s₀ k y).2) 0) :
    ∀ᶠ k in Filter.atTop, ∀ b : M, s₀ k b = 0 → ∃ g : GL (Fin 2) ℂ, ∀ w : Fin 2 → ℂ,
      g • w = ![modelDel (D.reading k b fun y ↦ (s₀ k y).1) 0 (complexToRealEuclidean (Fin 2) w),
        modelDel (D.reading k b fun y ↦ (s₀ k y).2) 0 (complexToRealEuclidean (Fin 2) w)] := by
  filter_upwards [D.eventually_mul_norm_le_norm_prod_modelDel_reading hg hα hρ₀ hs hs₁ hs₂]
    with k hk b hb
  set ℓ₀ := modelDel (D.reading k b fun y ↦ (s₀ k y).1) 0
  set ℓ₁ := modelDel (D.reading k b fun y ↦ (s₀ k y).2) 0
  set L : StdSpace (Fin 2) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![ℓ₀, ℓ₁]
  have hL : ∀ v, L (stdComplexStructure (Fin 2) v) = Complex.I • L v := fun v ↦ by
    ext i
    fin_cases i
    · simpa [L, ℓ₀, AlmostComplexStructure.ofComplexModule_apply] using
        (isComplexLinear_modelDel (D.reading k b fun y ↦ (s₀ k y).1) 0).apply v
    · simpa [L, ℓ₁, AlmostComplexStructure.ofComplexModule_apply] using
        (isComplexLinear_modelDel (D.reading k b fun y ↦ (s₀ k y).2) 0).apply v
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
    have h0 : (ℓ₀.prod ℓ₁) v = 0 := by
      simpa [L] using congr(((ContinuousLinearEquiv.finTwoArrow ℝ ℂ) $hv))
    have := hk b hb v
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hη)
  obtain ⟨g, hg⟩ := exists_generalLinearGroup_smul_eq_apply_complexToRealEuclidean hL hinj
  refine ⟨g, fun w ↦ (hg w).trans ?_⟩
  ext i
  fin_cases i <;> simp [L]

/-- If the pair of linear parts is bounded below by `η`, and at `z` with `‖z‖ ≤ 1` each `ℓⁱ z γ z`
is at most `C * (δ + ‖z‖) * ‖z‖`, where `4 C δ < η` and `4 C ‖z‖ < η`, then `z = 0`. -/
private theorem eq_zero_of_norm_mul_gaussian_le {ℓ₀ ℓ₁ : StdSpace (Fin 2) →L[ℝ] ℂ}
    {η C δ : ℝ} {z : StdSpace (Fin 2)} (hz : ‖z‖ ≤ 1)
    (hℓ : η * ‖z‖ ≤ ‖(ℓ₀.prod ℓ₁) z‖) (hδ : 4 * C * δ < η) (hzC : 4 * C * ‖z‖ < η)
    (h₀ : ‖ℓ₀ z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)‖ ≤ C * (δ + ‖z‖) * ‖z‖)
    (h₁ : ‖ℓ₁ z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)‖ ≤ C * (δ + ‖z‖) * ‖z‖) : z = 0 := by
  by_contra hz0
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hγ := three_div_four_le_exp_neg_norm_sq_div_four hz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h₀ h₁
  have hlt : 2 * (C * (δ + ‖z‖) * ‖z‖) < η * ‖z‖ := by nlinarith
  have hb (w : ℂ) (hw : ‖w‖ * Real.exp (-‖z‖ ^ 2 / 4) ≤ C * (δ + ‖z‖) * ‖z‖) :
      ‖w‖ < η * ‖z‖ := by nlinarith [norm_nonneg w]
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def] at hℓ
  exact (max_lt (hb _ h₀) (hb _ h₁)).not_ge hℓ

/-- **The corrected pair vanishes only at the base point.** Let `M` be a Hausdorff boundaryless
manifold, let `σ` be compatible with `J`, let `M` carry the metric `σ(·, J ·)`, let `α` be a
connection form, and let `D` be rescaled unitary charts with `ι = Fin 2` and `ρ₀ > 0`. Let the
pair `s₀` have asymptotically holomorphic components and be uniformly transverse with constant
`η`. Then there is `c > 0` such that, for large `k`, at every zero `b` of `s₀ k` and for every
`r ≤ c * η`, the only point of `ball 0 r` where both components of the pair corrected at `b`
with radius `r` read as `0` in the chart at `b` is `0`; and the same holds for `s₀ k` itself. -/
theorem eventually_eq_zero_iff_of_mem_ball [T2Space M] [I.Boundaryless] [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s₀ k b = 0 → ∀ r : ℝ, r ≤ c * η →
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) r,
        (D.reading k b ((fun y ↦ (s₀ k y).1) +
              D.basePointCorrection k b r fun y ↦ (s₀ k y).1) z = 0 ∧
            D.reading k b ((fun y ↦ (s₀ k y).2) +
              D.basePointCorrection k b r fun y ↦ (s₀ k y).2) z = 0 ↔ z = 0) ∧
        (D.reading k b (fun y ↦ (s₀ k y).1) z = 0 ∧
            D.reading k b (fun y ↦ (s₀ k y).2) z = 0 ↔ z = 0) := by
  rcases le_or_gt η 0 with hη | hη
  · -- For `η ≤ 0` the balls are empty.
    refine ⟨1, one_pos, Filter.Eventually.of_forall fun _ _ _ r hr z hz ↦ ?_⟩
    have := mem_ball_zero_iff.1 hz
    exact absurd ((norm_nonneg z).trans_lt this) (by linarith)
  obtain ⟨C₀, hC₀, h₀⟩ := D.exists_norm_modelDel_mul_gaussian_sub_reading_le hg hJ hα hρ₀ hs₁
  obtain ⟨C₁, hC₁, h₁⟩ := D.exists_norm_modelDel_mul_gaussian_sub_reading_le hg hJ hα hρ₀ hs₂
  rw [isAsymptoticallyHolomorphic_def] at hs₁ hs₂
  set C := C₀ + C₁ + 1
  have hmax : 0 < max η 1 := lt_max_of_lt_right one_pos
  refine ⟨min (1 / (4 * C)) (1 / max η 1), by positivity, ?_⟩
  filter_upwards [h₀, h₁, D.eventually_mul_norm_le_norm_prod_modelDel_reading hg hα hρ₀ hs
      (hs₁.1.mono fun k hk x ↦ (hk x).1.differentiableAt (by simp))
      (hs₂.1.mono fun k hk x ↦ (hk x).1.differentiableAt (by simp)),
    Real.eventually_mul_rpow_neg_half_lt (4 * C) hη, Real.eventually_lt_mul_sqrt 1 hρ₀,
    Filter.eventually_ge_atTop k₀]
    with k h₀k h₁k hℓk hδk hρk hk b hb r hr z hz
  have hzr := mem_ball_zero_iff.1 hz
  -- The radius is at most `1` and at most `η / (4 C)`.
  have hr1 : r ≤ 1 := hr.trans <| (mul_le_mul_of_nonneg_right (min_le_right _ _) hη.le).trans
    (by rw [one_div_mul_eq_div, div_le_one hmax]; exact le_max_left _ _)
  have hrC : 4 * C * r ≤ η := by
    have := (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le))
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at this
    linarith
  have hz1 : ‖z‖ ≤ 1 := hzr.le.trans hr1
  have hzC : 4 * C * ‖z‖ < η := by nlinarith
  have hb₁ : (s₀ k b).1 = 0 := by rw [hb]; rfl
  have hb₂ : (s₀ k b).2 = 0 := by rw [hb]; rfl
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  -- The errors of both components are at most `C * (δ + ‖z‖) * ‖z‖`.
  have hC₀' : C₀ * (δ + ‖z‖) * ‖z‖ ≤ C * (δ + ‖z‖) * ‖z‖ := by
    gcongr
    linarith
  have hC₁' : C₁ * (δ + ‖z‖) * ‖z‖ ≤ C * (δ + ‖z‖) * ‖z‖ := by
    gcongr
    linarith
  have he₁ := (h₀k b hb₁ z hz1).trans hC₀'
  have he₂ := (h₁k b hb₂ z hz1).trans hC₁'
  have hkey := fun hz₁ hz₂ ↦ eq_zero_of_norm_mul_gaussian_le hz1 (hℓk b hb z) hδk hzC hz₁ hz₂
  have hR0 (u : Π y, PowerBundle P k y) (hu : u b = 0) : D.reading k b u 0 = 0 := by
    rw [reading_eq_zero_iff, D.chart_symm_zero hk b]
    exact hu
  -- The reading of a corrected component is `R + χ (ℓ γ - R)`.
  have hcorr (u : Π y, PowerBundle P k y) :
      D.reading k b (u + D.basePointCorrection k b r u) z = D.reading k b u z +
        (chartCutoff r z : ℂ) * (modelDel (D.reading k b u) 0 z *
          (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - D.reading k b u z) := by
    rw [reading_add, Pi.add_apply, basePointCorrection_def,
      D.reading_sectionOfReading hk b _ (mem_ball_zero_iff.2 ((hzr.trans_le hr1).trans hρk))]
  -- If `R + χ g = 0` for `g = ℓ γ - R`, then `ℓ γ = (1 - χ) g`, which is at most `‖g‖`.
  have hcut (u : Π y, PowerBundle P k y)
      (h : D.reading k b (u + D.basePointCorrection k b r u) z = 0) :
      ‖modelDel (D.reading k b u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)‖ ≤
        ‖modelDel (D.reading k b u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) -
          D.reading k b u z‖ := by
    rw [hcorr] at h
    have heq : modelDel (D.reading k b u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) =
        ((1 - chartCutoff r z : ℝ) : ℂ) * (modelDel (D.reading k b u) 0 z *
          (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - D.reading k b u z) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination h
    refine (congrArg norm heq).trans_le ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (chartCutoff_le_one r z))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (chartCutoff_nonneg r z))
  refine ⟨⟨fun ⟨hz₁, hz₂⟩ ↦ hkey ((hcut _ hz₁).trans he₁) ((hcut _ hz₂).trans he₂), ?_⟩,
    ⟨fun ⟨hz₁, hz₂⟩ ↦ hkey (by rwa [hz₁, sub_zero] at he₁) (by rwa [hz₂, sub_zero] at he₂), ?_⟩⟩
  · rintro rfl
    rw [hcorr, hcorr, hR0 _ hb₁, hR0 _ hb₂]
    simp
  · rintro rfl
    exact ⟨hR0 _ hb₁, hR0 _ hb₂⟩

/-- **The zeros of a transverse pair are separated.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.eventually_eq_zero_iff_of_mem_ball`, with `M`
preconnected, a continuous metric and `η > 0`: there is `ρ₁ > 0` such that, for large `k`,
distinct zeros of `s₀ k` are at rescaled distance `rescaledDist I k` at least `2 * ρ₁`. -/
theorem exists_eventually_le_rescaledDist_of_eq_zero [T2Space M] [I.Boundaryless]
    [PreconnectedSpace M] [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2) :
    ∃ ρ₁ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : M, s₀ k a = 0 → s₀ k b = 0 → a ≠ b →
      2 * ρ₁ ≤ rescaledDist I k a b := by
  obtain ⟨c, hc, h⟩ := D.eventually_eq_zero_iff_of_mem_ball hg hJ hα hρ₀ hs hs₁ hs₂
  obtain ⟨ρ₁, hρ₁, hsep⟩ := D.exists_eventually_le_rescaledDist_of_chart_symm_mem hg hρ₀
    (S := fun k ↦ {b | s₀ k b = 0}) (Z := fun k ↦ {b | s₀ k b = 0})
    (r := c * η / 2) (by positivity) (by
      filter_upwards [h] with k hk a ha w hw hwZ
      have hwr : w ∈ ball (0 : StdSpace (Fin 2)) (c * η) :=
        closedBall_subset_ball (by linarith [mul_pos hc hη]) hw
      refine ((hk a ha (c * η) le_rfl w hwr).2.1 ⟨?_, ?_⟩)
      · rw [reading_eq_zero_iff, show s₀ k _ = 0 from hwZ]
        rfl
      · rw [reading_eq_zero_iff, show s₀ k _ = 0 from hwZ]
        rfl)
  exact ⟨ρ₁, hρ₁, hsep.mono fun k hk a b ha hb hab ↦ hk a ha b hb hab⟩

/-- **The pencil map of the corrected pair near a base point.** Under the hypotheses of
`RescaledUnitaryCharts.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading`,
for `k` large, at every zero `b` of `s₀ k` there is `g : GL (Fin 2) ℂ` such that for every `r`
with `r / 2 < ρ₀ * √k` and every `z ≠ 0` in the closed ball of radius `r / 2`, the pencil map of
the pair `s₀ k` with both components corrected at `b` with radius `r` takes at
`(D.chart k b).symm z` the value `g • [w]`, for `w = (complexToRealEuclidean (Fin 2)).symm z`.
The matrix `g` is the pair of linear parts `ℓⁱ = modelDel (D.reading k b sⁱ) 0` in complex
coordinates, as in that lemma. -/
theorem pencilMap_basePointCorrection_chart_symm [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : ∀ᶠ k in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s₀ k y).1) 0)
    (hs₂ : ∀ᶠ k in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s₀ k y).2) 0) :
    ∀ᶠ k in Filter.atTop, ∀ b : M, s₀ k b = 0 → ∃ g : GL (Fin 2) ℂ, ∀ r : ℝ,
      r / 2 < ρ₀ * √k → ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (r / 2), ∀ hz : z ≠ 0,
        pencilMap k (fun y ↦
            ((s₀ k y).1 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y,
              (s₀ k y).2 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y))
            ((D.chart k b).symm z) =
          g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  filter_upwards [D.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading hg hα hρ₀ hη
      hs hs₁ hs₂, Filter.eventually_ge_atTop k₀] with k hk hk₀ b hb
  obtain ⟨g, hg⟩ := hk b hb
  refine ⟨g, fun r hrk z hz hz0 ↦ ?_⟩
  set w := (complexToRealEuclidean (Fin 2)).symm z
  set γ : ℂ := ((Real.exp (-‖z‖ ^ 2 / 4) : ℝ) : ℂ)
  have hw : w ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hz0
  have hgw : g • w ≠ 0 := (smul_ne_zero_iff_ne g).2 hw
  have hγ : γ ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  -- Both corrected readings at `z` are `ℓⁱ z * γ z`, so together they are `γ z • g • w`.
  have hread : ![D.reading k b (fun y ↦ (s₀ k y).1 +
        D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y) z,
      D.reading k b (fun y ↦ (s₀ k y).2 +
        D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y) z] = γ • (g • w) := by
    rw [← Pi.add_def, ← Pi.add_def, D.reading_add_basePointCorrection_eqOn hk₀ b hrk _ hz,
      D.reading_add_basePointCorrection_eqOn hk₀ b hrk _ hz, hg w,
      (complexToRealEuclidean (Fin 2)).apply_symm_apply z]
    ext i
    fin_cases i <;> simp [mul_comm, γ]
  rw [D.pencilMap_chart_symm k b _ z (hread ▸ smul_ne_zero hγ hgw), Projectivization.smul_mk]
  simp only [hread]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ hgw).2 ⟨γ, rfl⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
