/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Cutoff
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Standard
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

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.basePointCorrection`: the correction at `x`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.reading_add_basePointCorrection_eqOn`: on the closed
  ball of radius `r / 2`, the corrected section reads as `ℓ γ`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`: at the zeros
  of an asymptotically holomorphic sequence, the correction has `1`-jet norm at most
  `C * (r + k ^ (-1/2))`.
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_mul_norm_le_norm_prod_modelDel_reading`:
  at the zeros of a uniformly transverse pair, the pair of linear parts is bounded below by `η`.
* `RescaledUnitaryCharts.eventually_exists_generalLinearGroup_smul_eq_modelDel_reading`, in the
  namespace `SymplecticGeometry`:
  at those zeros, the pair of linear parts in complex coordinates is some `g : GL (Fin 2) ℂ`.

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
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    D.exists_jetNorm_sectionOfReading_chartCutoff_mul_le hg hJ hα hρ₀ 1
  have hh : ContDiff ℝ 2 fun z : StdSpace ι ↦ Real.exp (-‖z‖ ^ 2 / 4) • z :=
    contDiff_gaussian.smul contDiff_id
  obtain ⟨K, hK0, hK⟩ := exists_jetNormAt_le_of_isCompact (𝕜 := ℝ) hh
    (isCompact_closedBall (0 : StdSpace ι) 1)
  set B₀ := max B' 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  refine ⟨C₁ * (B₀ * (K + 1)), ?_⟩
  filter_upwards [hs.1, hB, hB', hC₁, Filter.eventually_ge_atTop k₀] with k hsk hBk hB'k hC₁k hk
  intro b hb r hr hr1 y
  set R := D.reading k b (s k)
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  -- The bounds on the readings in the chart at `b`, on the ball of radius `11 / 10`.
  have hloc := hB'k (s k) (fun y ↦ ⟨((hsk y).1).of_le (by simp), ((hsk y).2).of_le (by simp)⟩)
    (fun y ↦ ⟨(hBk y).1, (hBk y).2.trans' (D.dbarJetNorm_mono _ _ _ (by norm_num : 1 ≤ 2))⟩) b
  have hball : closedBall (0 : StdSpace ι) r ⊆ ball 0 (11 / 10) :=
    closedBall_subset_ball (by linarith)
  have hR (z : StdSpace ι) (hz : z ∈ closedBall 0 r) :
      ContDiffAt ℝ 2 R z ∧ jetNormAt ℝ 2 R z ≤ B₀ :=
    ⟨(hloc z (hball hz)).1, (hloc z (hball hz)).2.1.trans (le_max_left _ _)⟩
  have h0r : (0 : StdSpace ι) ∈ closedBall 0 r := mem_closedBall_self hr.le
  -- The function cut off, `g = ℓ γ - R`, and its derivatives at the centre.
  set g : StdSpace ι → ℂ := fun z ↦ modelDel R 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - R z
  have hg2 (z : StdSpace ι) (hz : z ∈ closedBall 0 r) : ContDiffAt ℝ 2 g z := by
    have := ((modelDel R 0).contDiff.comp hh).contDiffAt.sub (hR z hz).1
    rwa [← mul_gaussian_eq_comp] at this
  have hg0 : g 0 = 0 := by
    simp [g, show R 0 = 0 by rw [reading_eq_zero_iff, D.chart_symm_zero hk b]; exact hb]
  have hdg0 : ‖fderiv ℝ g 0‖ ≤ B₀ * δ := by
    rw [fderiv_modelDel_mul_gaussian_sub_zero ((hR 0 h0r).1.differentiableAt two_ne_zero),
      norm_neg, ← D.dbarReading_zero_eq_modelDbar hk]
    exact (norm_le_jetNormAt 1 _ _).trans ((hloc 0 (hball h0r)).2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0))
  have hℓ : ‖modelDel R 0‖ ≤ B₀ :=
    ((norm_modelDel_le R 0).trans_eq (by rw [modelConnection_zero_eq_fderiv])).trans
      ((norm_fderiv_le_jetNormAt one_le_two R 0).trans (hR 0 h0r).2)
  -- The second derivative of `g` is at most `B₀ * K + B₀` on the closed ball.
  have hd2 (z : StdSpace ι) (hz : z ∈ closedBall 0 r) :
      ‖iteratedFDeriv ℝ 2 g z‖ ≤ B₀ * K + B₀ :=
    (norm_iteratedFDeriv_le_jetNormAt le_rfl g z).trans
      ((jetNormAt_mul_gaussian_sub_le _ (hR z hz).1).trans (add_le_add
        (mul_le_mul hℓ (hK z (closedBall_subset_closedBall hr1 hz)) (jetNormAt_nonneg _ _ _) hB₀)
        (hR z hz).2))
  set A := B₀ * δ + (B₀ * K + B₀) * r
  have hcut := hC₁k b (A := A) (g := g) hr hr1 (fun z hz ↦ (hg2 z hz).of_le (by norm_num))
    (fun z hz j hj ↦ by
      interval_cases j
      · simpa [hg0] using norm_sub_le_of_norm_iteratedFDeriv_two_le hg2 hdg0 hd2 hz
      · simpa [norm_iteratedFDeriv_one] using
          norm_fderiv_le_of_norm_iteratedFDeriv_two_le hg2 hdg0 hd2 hz) y
  rw [basePointCorrection_def]
  refine hcut.trans ?_
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg hB₀ hδ0, mul_nonneg (mul_nonneg hB₀ hK0) hδ0, mul_nonneg hB₀ hr.le]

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
  filter_upwards [isUniformlyTransversePair_def.1 hs, hs₁, hs₂, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0]
    with k hk hk₁ hk₂ hk₀ hk0 b hb
  -- At a zero, condition 1 of uniform transversality bounds the right inverses of the
  -- `(1,0)`-part, hence those of the linear parts.
  have hq := hk b
  rw [pairTransversalityQuantity_eq_max, hb, norm_zero, max_eq_right (mul_nonneg (by positivity)
    (inv_nonneg.2 (ContinuousLinearMap.rightInverseNorm_nonneg _)))] at hq
  refine (ContinuousLinearMap.le_inv_rightInverseNorm_iff_forall_mul_norm_le ?_).1
    (hq.trans (D.rpow_mul_inv_rightInverseNorm_pairOneZeroPart_le hg hα hρ₀ hk₀ hk0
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

end RescaledUnitaryCharts

end SymplecticGeometry

end
