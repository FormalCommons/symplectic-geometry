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
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Standard
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints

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

Off the centre of a ball of small radius `r` about a common zero `b`, the corrected pair is
small and nonzero, and its `1`-jet distance to `s₀ k` is at most `C * (r + k ^ (-1/2))`. So
condition 1 of uniform transversality survives with `η / 2`
(`SymplecticGeometry.RescaledUnitaryCharts.abs_pairTransversalityQuantity_add_sub_le_jetNorm`),
the rescaled `∂̄` of each corrected component is below `η / 6`, and
`SymplecticGeometry.norm_dbarFunction_pencilQuotient_lt_norm_delFunction`, applied to the pair or
to its swap according to which component dominates, gives `‖∂̄f‖ < ‖∂f‖` for the pencil quotient.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.basePointCorrection`: the correction at `x`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.reading_add_basePointCorrection`: on the chart ball,
  the corrected section reads as `R + χ (ℓ γ - R)`, for `R` the reading.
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
* `RescaledUnitaryCharts.zeroOnePart_powerConnection_eq_zero_of_reading_eventuallyEq`, in the
  namespace `SymplecticGeometry`: a section that reads near the centre as the corrected section
  has vanishing `(0,1)`-part for `J` at the centre; and
  `RescaledUnitaryCharts.frameEquiv_oneZeroPart_powerConnection_apply_of_reading_eventuallyEq`:
  its `(1,0)`-part there is, in the frame and the chart, the linear part `ℓ`.
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_eq_zero_iff_of_mem_ball`: on the ball of
  radius `r ≤ c * η` in the chart at a common zero, the corrected pair, and `s₀ k` itself,
  vanish only at the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.eventually_apply_chart_symm_ne_zero`: hence, at a
  common zero `b`, the pair `s₀ k` vanishes at no `(D.chart k b).symm z` with `z ≠ 0` in that ball.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_le_rescaledDist_of_eq_zero`: the
  common zeros of `s₀ k` are a uniform rescaled distance apart.
* `SymplecticGeometry.RescaledUnitaryCharts.pencilMap_basePointCorrection_chart_symm`: near a
  point `b`, off it, the pencil map of a pair corrected at `b` is `z ↦ g • [w]` in the chart, for
  `g` the matrix of the pair of linear parts at `b`.
* `SymplecticGeometry.RescaledUnitaryCharts.basePointCorrection_apply_eq_zero`: the correction
  vanishes off the image of the ball of radius `r`.
* `SymplecticGeometry.RescaledUnitaryCharts.norm_reading_add_basePointCorrection_sub_le`: the
  corrected reading is at least as near `ℓ γ` as the reading.
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_basePointCorrection`: the
  correction is smooth where the section is.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_add_basePointCorrection_le`: at the zeros
  of an asymptotically holomorphic sequence, the corrected section has norm at most `C * r` on
  the ball of radius `r`. The lemma after it bounds its rescaled `∂̄` by `C * (r + k ^ (-1/2))`
  at every point.
* `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_baseBall`, in the
  namespace `SymplecticGeometry`: off a base point, on a small ball about it, the pencil
  quotient of the corrected pair, or of its swap, has `‖∂̄f‖ < ‖∂f‖`.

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

/-- **The reading of a corrected section.** For `k₀ ≤ k` and `‖z‖ < ρ₀ * √k`, the reading at `x`
of `u + D.basePointCorrection k x r u` at `z` is `R z + χ z * (ℓ z * γ z - R z)`, for `R` the
reading of `u`, `χ = chartCutoff r`, `ℓ = modelDel R 0` and the Gaussian
`γ z = exp (-‖z‖ ^ 2 / 4)`. -/
theorem reading_add_basePointCorrection {k : ℕ} (hk : k₀ ≤ k) (x : M) (r : ℝ)
    (u : Π y, PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < ρ₀ * √k) :
    D.reading k x (u + D.basePointCorrection k x r u) z = D.reading k x u z +
      (chartCutoff r z : ℂ) * (modelDel (D.reading k x u) 0 z *
        (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - D.reading k x u z) := by
  rw [reading_add, Pi.add_apply, basePointCorrection_def,
    D.reading_sectionOfReading hk x _ (mem_ball_zero_iff.2 hz)]

/-- **The corrected section near the base point.** For `k₀ ≤ k` and `r / 2 < ρ₀ * √k`, on the
closed ball of radius `r / 2` the reading at `x` of `u + D.basePointCorrection k x r u` is
`ℓ γ`, for `ℓ = modelDel (D.reading k x u) 0` and the Gaussian `γ z = exp (-‖z‖ ^ 2 / 4)`. -/
theorem reading_add_basePointCorrection_eqOn {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ}
    (hrk : r / 2 < ρ₀ * √k) (u : Π y, PowerBundle P k y) :
    Set.EqOn (D.reading k x (u + D.basePointCorrection k x r u))
      (fun z ↦ modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ))
      (closedBall 0 (r / 2)) := by
  intro z hz
  rw [D.reading_add_basePointCorrection hk x r u
      (mem_ball_zero_iff.1 (closedBall_subset_ball hrk hz)), chartCutoff_eqOn_closedBall r hz]
  simp

/-- For `r > 0`, the correction at `x` vanishes at the points that are not the image under
`(D.chart k x).symm` of a point of the open ball of radius `r`. -/
theorem basePointCorrection_apply_eq_zero {k : ℕ} {x : M} {r : ℝ} (hr : 0 < r)
    (u : Π y, PowerBundle P k y) {y : M} (hy : y ∉ (D.chart k x).symm '' ball 0 r) :
    D.basePointCorrection k x r u y = 0 := by
  rw [basePointCorrection_def]
  exact D.sectionOfReading_chartCutoff_mul_apply_eq_zero hr _ hy

/-- **The corrected reading is nearer the linear model.** For `k₀ ≤ k` and `‖z‖ < ρ₀ * √k`, the
reading at `x` of `u + D.basePointCorrection k x r u` differs at `z` from `ℓ z * γ z` by at most
`‖ℓ z * γ z - R z‖`, for `R` the reading of `u`, `ℓ = modelDel R 0` and the Gaussian
`γ z = exp (-‖z‖ ^ 2 / 4)`. -/
theorem norm_reading_add_basePointCorrection_sub_le {k : ℕ} (hk : k₀ ≤ k) (x : M) (r : ℝ)
    (u : Π y, PowerBundle P k y) {z : StdSpace ι} (hz : ‖z‖ < ρ₀ * √k) :
    ‖D.reading k x (u + D.basePointCorrection k x r u) z -
        modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)‖ ≤
      ‖modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) - D.reading k x u z‖ := by
  rw [D.reading_add_basePointCorrection hk x r u hz]
  set m := modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)
  set R := D.reading k x u z
  -- The corrected reading is `ℓ γ - (1 - χ) (ℓ γ - R)`.
  have h : R + (chartCutoff r z : ℂ) * (m - R) - m =
      -(((1 - chartCutoff r z : ℝ) : ℂ) * (m - R)) := by
    push_cast
    ring
  rw [h, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 (chartCutoff_le_one r z))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (chartCutoff_nonneg r z))

/-- `ℓ γ` is `ℓ ∘ h` for `h z = γ z • z`. -/
private theorem mul_gaussian_eq_comp (ℓ : StdSpace ι →L[ℝ] ℂ) :
    (fun z ↦ ℓ z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)) =
      ⇑ℓ ∘ fun z : StdSpace ι ↦ Real.exp (-‖z‖ ^ 2 / 4) • z := by
  ext z
  simp [map_smul, Complex.real_smul, mul_comm]

/-- `ℓ γ - f` is `C^m` at `z` where `f` is. -/
private theorem contDiffAt_mul_gaussian_sub (ℓ : StdSpace ι →L[ℝ] ℂ) {m : ℕ∞}
    {f : StdSpace ι → ℂ} {z : StdSpace ι} (hf : ContDiffAt ℝ m f z) :
    ContDiffAt ℝ m (fun w ↦ ℓ w * (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) - f w) z := by
  have hh : ContDiff ℝ m fun w : StdSpace ι ↦ Real.exp (-‖w‖ ^ 2 / 4) • w :=
    contDiff_gaussian.smul contDiff_id
  have := (ℓ.contDiff.comp hh).contDiffAt.sub hf
  rwa [← mul_gaussian_eq_comp] at this

/-- **The correction is smooth where the section is.** For `k₀ ≤ k` and `0 < r < ρ₀ * √k`, if the
reading of `u` at `x` is `C^m` at every point of the closed ball of radius `r`, then the reading
of `D.basePointCorrection k x r u` in the chart at every point `y` is `C^m` at the centre. -/
theorem contDiffAt_reading_basePointCorrection [T2Space M] {m : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    (x : M) {r : ℝ} (hr : 0 < r) (hrk : r < ρ₀ * √k) {u : Π y, PowerBundle P k y}
    (hu : ∀ z ∈ closedBall (0 : StdSpace ι) r, ContDiffAt ℝ m (D.reading k x u) z) (y : M) :
    ContDiffAt ℝ m (D.reading k y (D.basePointCorrection k x r u)) 0 := by
  rw [basePointCorrection_def]
  exact D.contDiffAt_reading_sectionOfReading_chartCutoff_mul hk x hr hrk
    (fun z hz ↦ contDiffAt_mul_gaussian_sub _ (hu z hz)) y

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
    (norm_modelDel_le_jetNormAt one_le_two R).trans (hR 0 h01).2
  refine ⟨fun z hz ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact contDiffAt_mul_gaussian_sub _ (hR z hz).1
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

/-- Near the centre, the reading at `x` of `u + D.basePointCorrection k x r u` is `ℓ γ`, for
`ℓ = modelDel (D.reading k x u) 0` and the Gaussian `γ z = exp (-‖z‖ ^ 2 / 4)`, when
`0 < r` and `r / 2 < ρ₀ * √k`. -/
theorem reading_add_basePointCorrection_eventuallyEq {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ}
    (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) (u : Π y, PowerBundle P k y) :
    D.reading k x (u + D.basePointCorrection k x r u) =ᶠ[𝓝 0]
      fun z ↦ modelDel (D.reading k x u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) :=
  Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 (by positivity))
    (D.reading_add_basePointCorrection_eqOn hk x hrk u)

/-- If the reading at `x` of a section `w` agrees near `0` with that of
`u + D.basePointCorrection k x r u`, for `0 < r` and `r / 2 < ρ₀ * √k`, then the reading of `w`
is differentiable at `0`. -/
theorem differentiableAt_reading_of_reading_eventuallyEq {k : ℕ} (hk : k₀ ≤ k) {x : M} {r : ℝ}
    (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) {u w : Π y, PowerBundle P k y}
    (hw : D.reading k x w =ᶠ[𝓝 0] D.reading k x (u + D.basePointCorrection k x r u)) :
    DifferentiableAt ℝ (D.reading k x w) 0 :=
  ((modelDel (D.reading k x u) 0).differentiableAt.mul
    ((contDiff_ofReal_gaussian (n := 1)).differentiable one_ne_zero 0)).congr_of_eventuallyEq
    (hw.trans (D.reading_add_basePointCorrection_eventuallyEq hk x hr hrk u))

/-- **The `(0,1)`-part of the corrected section vanishes at the base point.** Let `ρ₀ > 0`,
`k₀ ≤ k` with `k ≠ 0`, `0 < r` and `r / 2 < ρ₀ * √k`. If the reading at `x` of a section `w`
agrees near `0` with that of `u + D.basePointCorrection k x r u`, then the `(0,1)`-part
`J.zeroOnePart` of `D_k w` at `x` vanishes. -/
theorem zeroOnePart_powerConnection_eq_zero_of_reading_eventuallyEq [∀ y, Nonempty (P y)]
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {r : ℝ} (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) {u w : Π y, PowerBundle P k y}
    (hw : D.reading k x w =ᶠ[𝓝 0] D.reading k x (u + D.basePointCorrection k x r u)) :
    J.zeroOnePart (powerConnection α k w x) = 0 := by
  refine D.zeroOnePart_powerConnection_eq_zero_of_modelDbar_reading hα hρ₀ hk hk0
    (D.differentiableAt_reading_of_reading_eventuallyEq hk hr hrk hw) ?_
  rw [modelDbar_congr_of_eventuallyEq
      (hw.trans (D.reading_add_basePointCorrection_eventuallyEq hk x hr hrk u)),
    modelDbar_mul_gaussian_eq_zero_of_isComplexLinear (isComplexLinear_modelDel _ 0)]

/-- **The `(1,0)`-part of the corrected section at the base point.** Under the hypotheses of
`RescaledUnitaryCharts.zeroOnePart_powerConnection_eq_zero_of_reading_eventuallyEq`,
the coordinate in the frame `D.frame k x x` of the `(1,0)`-part `J.oneZeroPart` of `D_k w` at `x`,
evaluated on a tangent vector `v`, is the linear part `modelDel (D.reading k x u) 0` of `u`
evaluated on the image of `v` under the derivative of the chart. -/
theorem frameEquiv_oneZeroPart_powerConnection_apply_of_reading_eventuallyEq
    [∀ y, Nonempty (P y)] (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) {x : M} {r : ℝ} (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k)
    {u w : Π y, PowerBundle P k y}
    (hw : D.reading k x w =ᶠ[𝓝 0] D.reading k x (u + D.basePointCorrection k x r u))
    (v : TangentSpace I x) :
    PowerBundle.frameEquiv (D.frame k x x) (J.oneZeroPart (powerConnection α k w x) v) =
      modelDel (D.reading k x u) 0 (mvfderiv I (D.chart k x) x v) := by
  rw [D.frameEquiv_oneZeroPart_powerConnection_apply hα hρ₀ hk hk0
      (D.differentiableAt_reading_of_reading_eventuallyEq hk hr hrk hw),
    modelDel_congr_of_eventuallyEq
      (hw.trans (D.reading_add_basePointCorrection_eventuallyEq hk x hr hrk u)),
    modelDel_mul_gaussian_zero_of_isComplexLinear (isComplexLinear_modelDel _ 0)]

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
  have hzρ : ‖z‖ < ρ₀ * √k := (hzr.trans_le hr1).trans hρk
  -- Where a corrected component reads as `0`, `ℓ γ` is at most `‖ℓ γ - R‖`.
  have hcut (u : Π y, PowerBundle P k y)
      (h : D.reading k b (u + D.basePointCorrection k b r u) z = 0) :
      ‖modelDel (D.reading k b u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ)‖ ≤
        ‖modelDel (D.reading k b u) 0 z * (Real.exp (-‖z‖ ^ 2 / 4) : ℂ) -
          D.reading k b u z‖ := by
    have := D.norm_reading_add_basePointCorrection_sub_le hk b r u hzρ
    rwa [h, zero_sub, norm_neg] at this
  refine ⟨⟨fun ⟨hz₁, hz₂⟩ ↦ hkey ((hcut _ hz₁).trans he₁) ((hcut _ hz₂).trans he₂), ?_⟩,
    ⟨fun ⟨hz₁, hz₂⟩ ↦ hkey (by rwa [hz₁, sub_zero] at he₁) (by rwa [hz₂, sub_zero] at he₂), ?_⟩⟩
  · rintro rfl
    rw [D.reading_add_basePointCorrection hk b r _ hzρ,
      D.reading_add_basePointCorrection hk b r _ hzρ, hR0 _ hb₁, hR0 _ hb₂]
    simp
  · rintro rfl
    exact ⟨hR0 _ hb₁, hR0 _ hb₂⟩

/-- **A zero of a transverse pair is isolated.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.eventually_eq_zero_iff_of_mem_ball`, there is `c > 0`
such that, for large `k`, at every zero `b` of `s₀ k`, the pair `s₀ k` does not vanish at
`(D.chart k b).symm z` for any `z ≠ 0` in `ball 0 (c * η)`. -/
theorem eventually_apply_chart_symm_ne_zero [T2Space M] [I.Boundaryless] [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s₀ k b = 0 →
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) (c * η), z ≠ 0 → s₀ k ((D.chart k b).symm z) ≠ 0 := by
  obtain ⟨c, hc, h⟩ := D.eventually_eq_zero_iff_of_mem_ball hg hJ hα hρ₀ hs hs₁ hs₂
  refine ⟨c, hc, h.mono fun k hk b hb z hz hz0 h0 ↦ hz0 ((hk b hb _ le_rfl z hz).2.1 ⟨?_, ?_⟩)⟩
  · rw [reading_eq_zero_iff, h0, Prod.fst_zero]
  · rw [reading_eq_zero_iff, h0, Prod.snd_zero]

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
  obtain ⟨c, hc, h⟩ := D.eventually_apply_chart_symm_ne_zero hg hJ hα hρ₀ hs hs₁ hs₂
  obtain ⟨ρ₁, hρ₁, hsep⟩ := D.exists_eventually_le_rescaledDist_of_chart_symm_mem hg hρ₀
    (S := fun k ↦ {b | s₀ k b = 0}) (Z := fun k ↦ {b | s₀ k b = 0})
    (r := c * η / 2) (by positivity) (by
      filter_upwards [h] with k hk a ha w hw hwZ
      by_contra hw0
      exact hk a ha w (closedBall_subset_ball (by linarith [mul_pos hc hη]) hw) hw0 hwZ)
  exact ⟨ρ₁, hρ₁, hsep.mono fun k hk a b ha hb hab ↦ hk a ha b hb hab⟩

/-- **The pencil map of the corrected pair near a base point.** Let `r / 2 < ρ₀ * √k`, and let
`g : GL (Fin 2) ℂ` act on `w` as the pair of linear parts `ℓⁱ = modelDel (D.reading k b sⁱ) 0`
of the components of `s` at `b`, evaluated at `complexToRealEuclidean (Fin 2) w`. Then for every
`z ≠ 0` in the closed ball of radius `r / 2`, the pencil map of the pair `s` with both components
corrected at `b` with radius `r` takes at `(D.chart k b).symm z` the value `g • [w]`, for
`w = (complexToRealEuclidean (Fin 2)).symm z`. -/
theorem pencilMap_basePointCorrection_chart_symm
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) {k : ℕ} (hk₀ : k₀ ≤ k) (b : M) {r : ℝ}
    (hrk : r / 2 < ρ₀ * √k) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (g : GL (Fin 2) ℂ)
    (hg : ∀ w : Fin 2 → ℂ,
      g • w = ![modelDel (D.reading k b fun y ↦ (s y).1) 0 (complexToRealEuclidean (Fin 2) w),
        modelDel (D.reading k b fun y ↦ (s y).2) 0 (complexToRealEuclidean (Fin 2) w)])
    {z : StdSpace (Fin 2)} (hz : z ∈ closedBall 0 (r / 2)) (hz0 : z ≠ 0) :
    pencilMap k (fun y ↦
        ((s y).1 + D.basePointCorrection k b r (fun y ↦ (s y).1) y,
          (s y).2 + D.basePointCorrection k b r (fun y ↦ (s y).2) y))
        ((D.chart k b).symm z) =
      g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
        ((LinearEquiv.map_ne_zero_iff _).2 hz0) := by
  set w := (complexToRealEuclidean (Fin 2)).symm z
  set γ : ℂ := ((Real.exp (-‖z‖ ^ 2 / 4) : ℝ) : ℂ)
  have hw : w ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hz0
  have hgw : g • w ≠ 0 := (smul_ne_zero_iff_ne g).2 hw
  have hγ : γ ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  -- Both corrected readings at `z` are `ℓⁱ z * γ z`, so together they are `γ z • g • w`.
  have hread : ![D.reading k b (fun y ↦ (s y).1 +
        D.basePointCorrection k b r (fun y ↦ (s y).1) y) z,
      D.reading k b (fun y ↦ (s y).2 +
        D.basePointCorrection k b r (fun y ↦ (s y).2) y) z] = γ • (g • w) := by
    rw [← Pi.add_def, ← Pi.add_def, D.reading_add_basePointCorrection_eqOn hk₀ b hrk _ hz,
      D.reading_add_basePointCorrection_eqOn hk₀ b hrk _ hz, hg w,
      (complexToRealEuclidean (Fin 2)).apply_symm_apply z]
    ext i
    fin_cases i <;> simp [mul_comm, γ]
  rw [D.pencilMap_chart_symm k b _ z (hread ▸ smul_ne_zero hγ hgw), Projectivization.smul_mk]
  simp only [hread]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ hgw).2 ⟨γ, rfl⟩

/-- **The corrected section is small near the base point.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`, there is
`C ≥ 0` such that, for large `k`, at every zero `b` of `s k`, for `r ≤ 1` and every `z` in the
ball of radius `r`, the corrected section `s k + D.basePointCorrection k b r (s k)` has norm at
most `C * r` at `(D.chart k b).symm z`. -/
theorem exists_norm_add_basePointCorrection_le [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ r : ℝ, r ≤ 1 →
      ∀ z ∈ ball (0 : StdSpace ι) r,
        ‖s k ((D.chart k b).symm z) + D.basePointCorrection k b r (s k) ((D.chart k b).symm z)‖ ≤
          C * r := by
  obtain ⟨C₀, hC₀, h₀⟩ := D.exists_norm_modelDel_mul_gaussian_sub_reading_le hg hJ hα hρ₀ hs
  obtain ⟨A, hA⟩ := (D.isAsymptoticallyHolomorphic_def _).1 hs |>.2 1
  refine ⟨max A 0 + 2 * C₀, by positivity, ?_⟩
  filter_upwards [h₀, hA, Filter.eventually_ge_atTop k₀, Filter.eventually_ge_atTop 1,
    Real.eventually_lt_mul_sqrt 1 hρ₀] with k h₀k hAk hk hk1 hρk b hb r hr1 z hz
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by norm_num)
  have hzr := mem_ball_zero_iff.1 hz
  have hz1 : ‖z‖ ≤ 1 := hzr.le.trans hr1
  set R := D.reading k b (s k)
  set ℓ := modelDel R 0
  set γ : ℂ := ((Real.exp (-‖z‖ ^ 2 / 4) : ℝ) : ℂ)
  have hℓ : ‖ℓ‖ ≤ max A 0 :=
    (norm_modelDel_le_jetNormAt le_rfl R).trans ((D.jetNorm_def k 1 (s k) b).symm.le.trans
      ((hAk b).1.trans (le_max_left _ _)))
  have hγ : ‖γ‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := sq_nonneg ‖z‖
    linarith
  have he := (D.norm_reading_add_basePointCorrection_sub_le hk b r (s k)
    (hzr.trans (hr1.trans_lt hρk))).trans (h₀k b hb z hz1)
  have hC : C₀ * (δ + ‖z‖) ≤ 2 * C₀ := by nlinarith
  have hℓz := mul_le_mul hℓ hzr.le (norm_nonneg _) (le_max_right A 0)
  rw [← Pi.add_apply, ← D.norm_reading]
  calc ‖D.reading k b (s k + D.basePointCorrection k b r (s k)) z‖
      ≤ ‖ℓ z * γ‖ + ‖D.reading k b (s k + D.basePointCorrection k b r (s k)) z - ℓ z * γ‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖ℓ‖ * ‖z‖ * 1 + C₀ * (δ + ‖z‖) * ‖z‖ := by
        refine add_le_add ?_ he
        rw [norm_mul]
        exact mul_le_mul (ℓ.le_opNorm z) hγ (norm_nonneg _) (by positivity)
    _ ≤ (max A 0 + 2 * C₀) * r := by nlinarith [norm_nonneg z]

/-- **The rescaled `∂̄` of the corrected section.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_basePointCorrection_le`, with `M` compact
and of finite dimension, a continuous metric and `P` with nonempty fibres, there is `C ≥ 0` such
that, for large `k`,
at every zero `b` of `s k`, for `0 < r ≤ 1` and at every point `y`, the corrected section
`s k + D.basePointCorrection k b r (s k)` has rescaled `∂̄` at most `C * (r + k ^ (-1/2))` at
`y`. -/
theorem exists_rpow_mul_norm_zeroOnePart_powerConnection_add_basePointCorrection_le [T2Space M]
    [I.Boundaryless] [FiniteDimensional ℝ E] [CompactSpace M] [∀ y, Nonempty (P y)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s k b = 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ y : M, (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k
          (fun y ↦ s k y + D.basePointCorrection k b r (s k) y) y)‖ ≤
        C * (r + (k : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨Cj, hCj⟩ := D.exists_jetNorm_basePointCorrection_le hg hJ hα hρ₀ hs
  obtain ⟨Cd, hCd⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs
  refine ⟨|Cd| + |Cj|, by positivity, ?_⟩
  filter_upwards [hCj, hCd, ((D.isAsymptoticallyHolomorphic_def _).1 hs).1,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ge_atTop 1,
    Real.eventually_lt_mul_sqrt 1 hρ₀] with k hCjk hCdk hsk hk hk1 hρk b hb r hr0 hr1 y
  have hk0 : k ≠ 0 := by omega
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hrk : r < ρ₀ * √k := hr1.trans_lt hρk
  have hsd : ContDiffAt ℝ 1 (D.reading k y (s k)) 0 := (hsk y).1.of_le (by simp)
  have hcd : ContDiffAt ℝ 1 (D.reading k y (D.basePointCorrection k b r (s k))) 0 :=
    D.contDiffAt_reading_basePointCorrection hk b hr0 hrk (fun z hz ↦
      D.contDiffAt_reading_of_forall_contDiffAt_zero hk b (closedBall_subset_ball hrk hz)
        fun x ↦ (hsk x).1.of_le (by simp)) y
  -- The rescaled `∂̄` of a sum is at most the sum of those of its terms.
  rw [← Pi.add_def, (powerConnection α k).isCovariantDerivativeOnUniv.add
    ((D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 hsd).mdifferentiableAt one_ne_zero)
    ((D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 hcd).mdifferentiableAt one_ne_zero),
    J.zeroOnePart_add]
  have h₁ := hCdk y
  have h₂ := (D.rpow_mul_norm_zeroOnePart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0
    (hcd.differentiableAt one_ne_zero)).trans (hCjk b hb r hr0 hr1 y)
  have hd := mul_le_mul (le_abs_self Cd) (le_add_of_nonneg_left hr0.le) hδ0 (abs_nonneg Cd)
  have hj := mul_le_mul_of_nonneg_right (le_abs_self Cj) (by positivity : 0 ≤ r + δ)
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_add_le _ _)
    (by positivity)).trans ?_
  rw [mul_add]
  linarith

/-- **`∂` dominates `∂̄` for the corrected pair near a base point.** Let `M` be a compact
Hausdorff boundaryless manifold with a continuous metric `σ(·, J ·)`, for `σ` compatible with
`J`, let `α` be a connection form, and let `D` be rescaled unitary charts with `ι = Fin 2` and
`ρ₀ > 0`. Let the pair `s₀` have asymptotically holomorphic components and be uniformly
transverse with constant `η > 0`. Then there is `c > 0` such that, for large `k`, at every zero
`b` of `s₀ k`, for `0 < r ≤ c` and `z ≠ 0` in `ball 0 r`, at `y = (D.chart k b).symm z` the pair
`s` with both components corrected at `b` with radius `r` satisfies `‖∂̄f y‖ < ‖∂f y‖`, for `f`
the pencil quotient of `s` if `‖s y‖ ≤ 2 * ‖(s y).1‖`, and for `f` that of the swapped pair
`y ↦ (s y).swap` otherwise. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_baseBall [T2Space M] [I.Boundaryless]
    [FiniteDimensional ℝ E] [CompactSpace M] [∀ y, Nonempty (P y)]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s₀)
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2) :
    ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ b : M, s₀ k b = 0 → ∀ r : ℝ, 0 < r → r ≤ c →
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) r, z ≠ 0 →
      ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
        s = (fun y ↦ ((s₀ k y).1 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y,
          (s₀ k y).2 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y)) →
        (‖s ((D.chart k b).symm z)‖ ≤ 2 * ‖(s ((D.chart k b).symm z)).1‖ →
          ‖J.dbarFunction (pencilQuotient k s) ((D.chart k b).symm z)‖ <
            ‖J.delFunction (pencilQuotient k s) ((D.chart k b).symm z)‖) ∧
        (2 * ‖(s ((D.chart k b).symm z)).1‖ < ‖s ((D.chart k b).symm z)‖ →
          ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) ((D.chart k b).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) ((D.chart k b).symm z)‖) := by
  obtain ⟨c₀, hc₀, hzero⟩ := D.eventually_eq_zero_iff_of_mem_ball hg hJ hα hρ₀ hs hs₁ hs₂
  obtain ⟨N₁, hN₁, hn₁⟩ := D.exists_norm_add_basePointCorrection_le hg hJ hα hρ₀ hs₁
  obtain ⟨N₂, hN₂, hn₂⟩ := D.exists_norm_add_basePointCorrection_le hg hJ hα hρ₀ hs₂
  obtain ⟨B₁, hB₁, hdb₁⟩ :=
    D.exists_rpow_mul_norm_zeroOnePart_powerConnection_add_basePointCorrection_le hg hJ hα hρ₀ hs₁
  obtain ⟨B₂, hB₂, hdb₂⟩ :=
    D.exists_rpow_mul_norm_zeroOnePart_powerConnection_add_basePointCorrection_le hg hJ hα hρ₀ hs₂
  obtain ⟨J₁, hj₁⟩ := D.exists_jetNorm_basePointCorrection_le hg hJ hα hρ₀ hs₁
  obtain ⟨J₂, hj₂⟩ := D.exists_jetNorm_basePointCorrection_le hg hJ hα hρ₀ hs₂
  set K := N₁ + N₂ + B₁ + B₂ + |J₁| + |J₂| + 1
  refine ⟨min (min 1 (c₀ * η)) (η / (24 * K)), by positivity, ?_⟩
  filter_upwards [hzero, hn₁, hn₂, hdb₁, hdb₂, hj₁, hj₂,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₁).1,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₂).1,
    isUniformlyTransversePair_def.1 hs, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt (24 * K) hη]
    with k hzk hn₁k hn₂k hdb₁k hdb₂k hj₁k hj₂k hs₁k hs₂k hQk hk hk0 hρk hδk
      b hb r hr0 hrc z hz hz0 s hsdef
  subst hsdef
  set y := (D.chart k b).symm z
  set δ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hr1 : r ≤ 1 := hrc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrη : r ≤ c₀ * η := hrc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrK : 24 * K * r ≤ η := by
    have := hrc.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hrk : r < ρ₀ * √k := hr1.trans_lt hρk
  have hb₁ : (s₀ k b).1 = 0 := by rw [hb, Prod.fst_zero]
  have hb₂ : (s₀ k b).2 = 0 := by rw [hb, Prod.snd_zero]
  -- Each of the constants is at most `K`, and gives a bound below `η / 12`.
  obtain ⟨hKN₁, hKN₂, hKB₁, hKB₂, hKJ₁, hKJ₂⟩ : N₁ ≤ K ∧ N₂ ≤ K ∧ B₁ ≤ K ∧ B₂ ≤ K ∧ |J₁| ≤ K ∧
      |J₂| ≤ K := by
    simp only [K]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg J₁, abs_nonneg J₂]
  have hlt (X : ℝ) (hX : X ≤ K) : X * (r + δ) < η / 12 := by
    have := mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ r + δ)
    nlinarith
  -- The components and their corrections are `C¹` at `y`.
  have hd₁ : ContDiffAt ℝ 1 (D.reading k y fun y ↦ (s₀ k y).1) 0 := (hs₁k y).1.of_le (by simp)
  have hd₂ : ContDiffAt ℝ 1 (D.reading k y fun y ↦ (s₀ k y).2) 0 := (hs₂k y).1.of_le (by simp)
  have hc (u : Π y, PowerBundle P k y) (hu : ∀ x, ContDiffAt ℝ 1 (D.reading k x u) 0) :
      ContDiffAt ℝ 1 (D.reading k y (D.basePointCorrection k b r u)) 0 :=
    D.contDiffAt_reading_basePointCorrection hk b hr0 hrk (fun w hw ↦
      D.contDiffAt_reading_of_forall_contDiffAt_zero hk b (closedBall_subset_ball hrk hw) hu) y
  have hc₁ := hc _ fun x ↦ (hs₁k x).1.of_le (by simp)
  have hc₂ := hc _ fun x ↦ (hs₂k x).1.of_le (by simp)
  have hm (u : Π y, PowerBundle P k y) (hu : ContDiffAt ℝ 1 (D.reading k y u) 0) :=
    (D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 hu).mdifferentiableAt one_ne_zero
  have hadd (u v : Π y, PowerBundle P k y) (hu : ContDiffAt ℝ 1 (D.reading k y u) 0)
      (hv : ContDiffAt ℝ 1 (D.reading k y v) 0) :
      ContDiffAt ℝ 1 (D.reading k y fun y ↦ u y + v y) 0 := by
    rw [← Pi.add_def, D.reading_add]
    exact hu.add hv
  set t : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦
    (D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y,
      D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y)
  set s : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦
    ((s₀ k y).1 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).1) y,
      (s₀ k y).2 + D.basePointCorrection k b r (fun y ↦ (s₀ k y).2) y)
  have hst : s = s₀ k + t := funext fun y ↦ (Prod.mk_add_mk _ _ _ _).symm
  have hms₁ := hm _ (hadd _ _ hd₁ hc₁)
  have hms₂ := hm _ (hadd _ _ hd₂ hc₂)
  -- The corrected pair is small at `y`, and does not vanish there.
  have hnorm : ‖s y‖ < η / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hKN₁ hr0.le
    have h₂ := mul_le_mul_of_nonneg_right hKN₂ hr0.le
    rw [Prod.norm_def]
    refine max_lt ((hn₁k b hb₁ r hr1 z hz).trans_lt ?_) ((hn₂k b hb₂ r hr1 z hz).trans_lt ?_) <;>
      linarith
  have hne : s y ≠ 0 := by
    intro h0
    refine hz0 (((hzk b hb r hrη z hz).1.1 ⟨?_, ?_⟩))
    · rw [reading_eq_zero_iff]
      exact congrArg Prod.fst h0
    · rw [reading_eq_zero_iff]
      exact congrArg Prod.snd h0
  -- Condition 1 holds at `y` with `η / 2`.
  have hQ : η / 2 ≤ pairTransversalityQuantity J α k s y := by
    have h := D.abs_pairTransversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk hk0 (s := s₀ k)
      (t := t) (hm _ hd₁) (hm _ hd₂) (hm _ hc₁) (hm _ hc₂)
      (hc₁.differentiableAt one_ne_zero) (hc₂.differentiableAt one_ne_zero)
    rw [← hst] at h
    have hj (Cj : ℝ) (hCj : |Cj| ≤ K) (u : Π y, PowerBundle P k y)
        (hu : D.jetNorm k 1 u y ≤ Cj * (r + δ)) : D.jetNorm k 1 u y ≤ η / 12 :=
      (hu.trans (mul_le_mul_of_nonneg_right (le_abs_self Cj) (by positivity))).trans
        (hlt _ hCj).le
    have hmax := max_le (hj J₁ hKJ₁ _ (hj₁k b hb₁ r hr0 hr1 y))
      (hj J₂ hKJ₂ _ (hj₂k b hb₂ r hr0 hr1 y))
    have := hQk y
    have := (abs_le.1 h).1
    nlinarith [le_max_left (D.jetNorm k 1 (fun y ↦ (t y).1) y)
      (D.jetNorm k 1 (fun y ↦ (t y).2) y)]
  have hdb₁' : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      ‖J.zeroOnePart (powerConnection α k (fun y' ↦ (s y').1) y)‖ < η / 2 / 3 :=
    (hdb₁k b hb₁ r hr0 hr1 y).trans_lt
      ((hlt B₁ hKB₁).trans_le (by linarith))
  have hdb₂' : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      ‖J.zeroOnePart (powerConnection α k (fun y' ↦ (s y').2) y)‖ < η / 2 / 3 :=
    (hdb₂k b hb₂ r hr0 hr1 y).trans_lt
      ((hlt B₂ hKB₂).trans_le (by linarith))
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have h₁ne : (s y).1 ≠ 0 := Prod.fst_ne_zero_of_norm_le_mul_norm_fst hne hy
    obtain ⟨g, hgi, hgn⟩ :=
      (le_pairTransversalityQuantity_iff hk0 (half_pos hη) s y).1 hQ hnorm
    exact norm_dbarFunction_pencilQuotient_lt_norm_delFunction h₁ne hy hms₁ hms₂ hgi hgn
      hdb₁' hdb₂'
  · -- Off the region of the first component, the second one dominates.
    have h₂ne : (s y).2 ≠ 0 := Prod.snd_ne_zero_of_norm_fst_lt (by linarith [norm_nonneg (s y).1])
    obtain ⟨g, hgi, hgn⟩ :=
      (le_pairTransversalityQuantity_iff hk0 (half_pos hη) (fun y ↦ (s y).swap) y).1
        ((pairTransversalityQuantity_swap (J := J) (α := α) k s y).symm ▸ hQ)
        ((Prod.norm_swap (s y)).trans_lt hnorm)
    have hy₂ : ‖(s y).swap‖ ≤ 2 * ‖((s y).swap).1‖ := by
      rw [Prod.norm_swap, Prod.fst_swap]
      exact Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le hy.le
    exact norm_dbarFunction_pencilQuotient_lt_norm_delFunction (s := fun y ↦ (s y).swap) (y := y)
      h₂ne hy₂ hms₂ hms₁ hgi hgn hdb₂' hdb₁'

end RescaledUnitaryCharts

end SymplecticGeometry

end
