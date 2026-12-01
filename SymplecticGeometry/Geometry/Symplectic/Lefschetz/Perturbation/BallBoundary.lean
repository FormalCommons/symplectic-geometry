/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.BasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
import SymplecticGeometry.Analysis.Calculus.TangentCone.ComplBall
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.RegularPoint

/-!
# The pencil quotient on the boundary of a correction ball

In Donaldson's construction, a pair `s` of sections is changed to a pair `s'` that agrees with
`s` off the image `(D.chart k x).symm '' ball 0 r` of a ball in the chart at `x`. Inside that
image the per-ball estimates apply, and off the image of the closed ball the summed pair is `s`
near the point. This file treats the points `(D.chart k x).symm z` with `r ≤ ‖z‖`, in particular
those of the sphere `‖z‖ = r`: there the readings in the chart of the pencil quotients of `s` and
`s'` agree on the complement of the open ball, which is a set of unique differentiability
(`uniqueDiffOn_compl_ball`), so their derivatives at `z` agree, and so do `∂̄` and `∂` of the
pencil quotients at `(D.chart k x).symm z`, for any almost complex structure.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.chart_symm_notMem_image_ball_of_le_norm`: for
  `r ≤ ‖w‖ < ρ₀ * √k`, the point `(D.chart k x).symm w` is not in the image of the ball of
  radius `r`.
* `SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientReading_eq_of_le_norm`: the
  derivatives at `z` of the readings of the two pencil quotients agree.
* `SymplecticGeometry.RescaledUnitaryCharts.dbarFunction_pencilQuotient_eq_of_le_norm` and
  `SymplecticGeometry.RescaledUnitaryCharts.delFunction_pencilQuotient_eq_of_le_norm`: hence `∂̄`
  and `∂` of the two pencil quotients agree at `(D.chart k x).symm z`. Applied to the swapped
  pairs `fun y ↦ (s y).swap` and `fun y ↦ (s' y).swap`, they give the same for the quotients of
  the swapped pairs, where the second components do not vanish.
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_criticalPointCorrection`: the
  readings of the correction at a critical point are `C^m` at the centre of every chart.
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_basePointCorrection_of_mem_ball`
  and
  `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_criticalPointCorrection_of_mem_ball`:
  the readings at `x` of the corrections at `x` are `C^m` at every point of the ball of radius
  `ρ₀ * √k`, so the corrected pairs meet the differentiability hypotheses above.
* `IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_of_le_norm`,
  in the namespace `SymplecticGeometry.RescaledUnitaryCharts`: for a pair `s` that is uniformly
  transverse in the sense of `∂` of the pencil quotient and `k` large, a pair `s'` that agrees
  with `s k` off the image of the ball of radius `r` has `‖∂̄f‖ < ‖∂f‖` at the points
  `(D.chart k x).symm z` with `r ≤ ‖z‖` that are far from the critical set of `s k`, for `f` the
  pencil quotient of `s'` where the first component of `s k` does not vanish, and for that of the
  swapped pair where the second does not. It combines the equalities above with
  `IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction` and its
  `_swap` form. Both the boundary of the ball about a base point and that of the ball about a
  critical point use it.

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

/-! ### Pairs that agree off a chart ball -/

section BallBoundary

variable {k : ℕ} {x : M} {r : ℝ} {s s' : Π y, PowerBundle P k y × PowerBundle P k y}

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- For `r ≤ ‖w‖ < ρ₀ * √k`, the point `(D.chart k x).symm w` does not lie in the image under
`(D.chart k x).symm` of the ball of radius `r`. -/
theorem chart_symm_notMem_image_ball_of_le_norm (hk : k₀ ≤ k) (x : M) {w : StdSpace ι}
    (hrw : r ≤ ‖w‖) (hw : ‖w‖ < ρ₀ * √k) :
    (D.chart k x).symm w ∉ (D.chart k x).symm '' ball 0 r := by
  rw [(D.chart k x).symm.injOn.mem_image_iff
      (by simpa using D.ball_subset_target_of_le hk x (hrw.trans hw.le))
      (by simpa using D.ball_subset_target hk x (mem_ball_zero_iff.2 hw)),
    mem_ball_zero_iff, not_lt]
  exact hrw

variable (hk : k₀ ≤ k) (hs : ∀ y ∉ (D.chart k x).symm '' ball 0 r, s' y = s y)
  {z : StdSpace ι} (hrz : r ≤ ‖z‖) (hz : ‖z‖ < ρ₀ * √k)
  (h₀ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).1) z)
  (h₁ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).2) z)
  (h₀' : DifferentiableAt ℝ (D.reading k x fun y ↦ (s' y).1) z)
  (h₁' : DifferentiableAt ℝ (D.reading k x fun y ↦ (s' y).2) z)
  (hne : D.reading k x (fun y ↦ (s y).1) z ≠ 0)

include hk hs hrz hz h₀ h₁ h₀' h₁' hne

/-- **The derivative of the reading of the pencil quotient on the boundary of a ball.** Let the
pairs `s` and `s'` agree off the image of the ball of radius `r` in the chart at `x`, and let
`r ≤ ‖z‖ < ρ₀ * √k`. If the readings at `x` of the components of `s` and of `s'` are
differentiable at `z`, and that of the first component of `s` does not vanish at `z`, then the
readings of the pencil quotients of `s` and `s'` have the same derivative at `z`. -/
theorem fderiv_quotientReading_eq_of_le_norm :
    fderiv ℝ (D.quotientReading k x s') z = fderiv ℝ (D.quotientReading k x s) z := by
  -- Near `z` and outside the ball of radius `r`, the two readings agree.
  have heq : ∀ w : StdSpace ι, r ≤ ‖w‖ → ‖w‖ < ρ₀ * √k →
      D.quotientReading k x s' w = D.quotientReading k x s w := fun w hrw hw ↦ by
    simp only [quotientReading_def, reading_def,
      hs _ (D.chart_symm_notMem_image_ball_of_le_norm hk x hrw hw)]
  have hne' : D.reading k x (fun y ↦ (s' y).1) z ≠ 0 := by
    rw [reading_def, hs _ (D.chart_symm_notMem_image_ball_of_le_norm hk x hrz hz)]
    rwa [reading_def] at hne
  have hzs : z ∈ (ball (0 : StdSpace ι) r)ᶜ := by
    rwa [Set.mem_compl_iff, mem_ball_zero_iff, not_lt]
  have hev : D.quotientReading k x s' =ᶠ[𝓝[(ball 0 r)ᶜ] z] D.quotientReading k x s := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw hwr
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hwr
    exact heq w hwr (mem_ball_zero_iff.1 hw)
  have hd := (D.differentiableAt_quotientReading h₀ h₁ hne).hasFDerivAt.hasFDerivWithinAt
    (s := (ball 0 r)ᶜ)
  exact (uniqueDiffOn_compl_ball 0 r z hzs).eq
    (D.differentiableAt_quotientReading h₀' h₁' hne').hasFDerivAt.hasFDerivWithinAt
    (hd.congr_of_eventuallyEq hev (heq z hrz hz))

/-- **`∂̄` of the pencil quotient on the boundary of a ball.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientReading_eq_of_le_norm`, for every almost
complex structure `J'`, `∂̄` of the pencil quotients of `s` and `s'` agree at the point
`(D.chart k x).symm z`. For the quotients of the swapped pairs, apply it to
`fun y ↦ (s y).swap` and `fun y ↦ (s' y).swap`. -/
theorem dbarFunction_pencilQuotient_eq_of_le_norm (J' : SmoothAlmostComplexStructure I M) :
    J'.dbarFunction (pencilQuotient k s') ((D.chart k x).symm z) =
      J'.dbarFunction (pencilQuotient k s) ((D.chart k x).symm z) := by
  have hzt := D.ball_subset_target hk x (mem_ball_zero_iff.2 hz)
  ext v
  rw [dbarFunction_symm_apply (D.chart k x) hzt, dbarFunction_symm_apply (D.chart k x) hzt]
  simp_rw [← D.quotientReading_eq_pencilQuotient]
  rw [flatDbarWith_def, flatDbarWith_def,
    D.fderiv_quotientReading_eq_of_le_norm hk hs hrz hz h₀ h₁ h₀' h₁' hne]

/-- **`∂` of the pencil quotient on the boundary of a ball.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.fderiv_quotientReading_eq_of_le_norm`, for every almost
complex structure `J'`, `∂` of the pencil quotients of `s` and `s'` agree at the point
`(D.chart k x).symm z`. For the quotients of the swapped pairs, apply it to
`fun y ↦ (s y).swap` and `fun y ↦ (s' y).swap`. -/
theorem delFunction_pencilQuotient_eq_of_le_norm (J' : SmoothAlmostComplexStructure I M) :
    J'.delFunction (pencilQuotient k s') ((D.chart k x).symm z) =
      J'.delFunction (pencilQuotient k s) ((D.chart k x).symm z) := by
  have hzt := D.ball_subset_target hk x (mem_ball_zero_iff.2 hz)
  ext v
  rw [delFunction_symm_apply (D.chart k x) hzt, delFunction_symm_apply (D.chart k x) hzt]
  simp_rw [← D.quotientReading_eq_pencilQuotient]
  rw [flatDelWith_def, flatDelWith_def,
    D.fderiv_quotientReading_eq_of_le_norm hk hs hrz hz h₀ h₁ h₀' h₁' hne]

end BallBoundary

/-! ### Smoothness of the corrections -/

section Corrections

/-- For `k₀ ≤ k` and `0 < r < ρ₀ * √k`, if the readings at `x` of both components of a pair `s`
are `C^m` on the closed ball of radius `r`, and that of the first does not vanish there, then
for every shift `c` the reading at every point `y` of the correction of `s` at the critical
point `x` is `C^m` at the centre. -/
theorem contDiffAt_reading_criticalPointCorrection [T2Space M] [DecidableEq ι] {m : ℕ∞}
    {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ} (hr : 0 < r) (hrk : r < ρ₀ * √k) (c : ℂ)
    {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (h₀ : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k x fun y ↦ (s y).1) w)
    (h₁ : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k x fun y ↦ (s y).2) w)
    (hne : ∀ w ∈ closedBall (0 : StdSpace ι) r, D.reading k x (fun y ↦ (s y).1) w ≠ 0)
    (y : M) :
    ContDiffAt ℝ m (D.reading k y (D.criticalPointCorrection k x r c s)) 0 := by
  rw [criticalPointCorrection_def]
  refine D.contDiffAt_reading_sectionOfReading_chartCutoff_mul hk x hr hrk (fun w hw ↦ ?_) y
  exact (((D.contDiffAt_quotientReading (h₀ w hw) (h₁ w hw) (hne w hw)).sub
    (D.contDiff_quotientModel k x s 0).contDiffAt).sub contDiffAt_const).mul (h₀ w hw)

variable [T2Space M] {m : ℕ∞} {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ} (hr : 0 < r)
  (hrk : r < ρ₀ * √k) {z : StdSpace ι} (hz : ‖z‖ < ρ₀ * √k)

include hk hr hrk hz

/-- If the reading at `x` of a section `u` is `C^m` on the closed ball of radius `r`, the reading
at `x` of the correction of `u` at the base point `x` is `C^m` at every point `z` of the ball of
radius `ρ₀ * √k`. -/
theorem contDiffAt_reading_basePointCorrection_of_mem_ball {u : Π y, PowerBundle P k y}
    (hu : ∀ w ∈ closedBall (0 : StdSpace ι) r, ContDiffAt ℝ m (D.reading k x u) w) :
    ContDiffAt ℝ m (D.reading k x (D.basePointCorrection k x r u)) z :=
  D.contDiffAt_reading_of_chart_change hk x (mem_ball_zero_iff.2 hz)
    (D.contDiffAt_reading_basePointCorrection hk x hr hrk hu _)

/-- If the readings at `x` of both components of a pair `s` are `C^m` on the closed ball of
radius `r`, and that of the first does not vanish there, then for every shift `c` the reading at
`x` of the correction of `s` at the critical point `x` is `C^m` at every point `z` of the ball of
radius `ρ₀ * √k`. -/
theorem contDiffAt_reading_criticalPointCorrection_of_mem_ball [DecidableEq ι] (c : ℂ)
    {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (h₀ : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k x fun y ↦ (s y).1) w)
    (h₁ : ∀ w ∈ closedBall (0 : StdSpace ι) r,
      ContDiffAt ℝ m (D.reading k x fun y ↦ (s y).2) w)
    (hne : ∀ w ∈ closedBall (0 : StdSpace ι) r, D.reading k x (fun y ↦ (s y).1) w ≠ 0) :
    ContDiffAt ℝ m (D.reading k x (D.criticalPointCorrection k x r c s)) z :=
  D.contDiffAt_reading_of_chart_change hk x (mem_ball_zero_iff.2 hz)
    (D.contDiffAt_reading_criticalPointCorrection hk x hr hrk c h₀ h₁ hne _)

end Corrections

end RescaledUnitaryCharts

/-! ### `∂̄ < ∂` on the boundary of a ball, far from the critical set -/

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle Circle P] [∀ x, Nonempty (P x)]
  [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **`∂` dominates `∂̄` on the boundary of a correction ball, far from the critical set.** Let
`M` be closed and Hausdorff, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`. Let the pair `s` of asymptotically holomorphic sequences be
uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of `∂` of the
pencil quotient with constants `η` and `η' > 0`. Let `ρ > 0`. For `k` large, let `s'` agree with
`s k` off the image `(D.chart k x).symm '' ball 0 r`, let `r ≤ ‖z‖ < ρ₀ * √k`, let the readings
at `x` of the components of `s'` be differentiable at `z`, and let the point
`w = (D.chart k x).symm z` be at rescaled distance at least `ρ` from every point of
`pencilCriticalSet J k (s k)`. Then:
* if `(s k w).1 ≠ 0`, the pencil quotient `f` of `s'` satisfies `‖∂̄f w‖ < ‖∂f w‖`;
* if `(s k w).2 ≠ 0`, the pencil quotient of the swapped pair `y ↦ (s' y).swap` satisfies the
  same strict inequality at `w`. -/
theorem IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_of_le_norm
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht₁ : IsUniformlyTransversePair J α η s) (ht : D.IsUniformlyTransverseQuotientDel η η' s)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (r : ℝ)
      (s' : Π y, PowerBundle P k y × PowerBundle P k y) (z : StdSpace ι),
      (∀ y ∉ (D.chart k x).symm '' ball 0 r, s' y = s k y) → r ≤ ‖z‖ → ‖z‖ < ρ₀ * √k →
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s' y).1) z →
      DifferentiableAt ℝ (D.reading k x fun y ↦ (s' y).2) z →
      (∀ a ∈ pencilCriticalSet J k (s k), ρ ≤ rescaledDist I k a ((D.chart k x).symm z)) →
      ((s k ((D.chart k x).symm z)).1 ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k s') ((D.chart k x).symm z)‖ <
          ‖J.delFunction (pencilQuotient k s') ((D.chart k x).symm z)‖) ∧
      ((s k ((D.chart k x).symm z)).2 ≠ 0 →
        ‖J.dbarFunction (pencilQuotient k fun y ↦ (s' y).swap) ((D.chart k x).symm z)‖ <
          ‖J.delFunction (pencilQuotient k fun y ↦ (s' y).swap) ((D.chart k x).symm z)‖) := by
  filter_upwards [Filter.eventually_ge_atTop k₀,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₀).1,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₁).1,
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction D hg hJ hα
      hρ₀ hη hη' hs₀ hs₁ ht₁ ht hρ,
    IsUniformlyTransverseQuotientDel.eventually_norm_dbarFunction_lt_norm_delFunction_swap D hg
      hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht hρ]
    with k hk hc₀ hc₁ hreg hreg' x r s' z hs hrz hz h₀' h₁' hfar
  have h₀ := (D.contDiffAt_reading_of_forall_contDiffAt_zero hk x (mem_ball_zero_iff.2 hz)
    fun y ↦ (hc₀ y).1).differentiableAt (by simp)
  have h₁ := (D.contDiffAt_reading_of_forall_contDiffAt_zero hk x (mem_ball_zero_iff.2 hz)
    fun y ↦ (hc₁ y).1).differentiableAt (by simp)
  have hs' : ∀ y ∉ (D.chart k x).symm '' ball 0 r, (s' y).swap = (s k y).swap :=
    fun y hy ↦ by rw [hs y hy]
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · have hR : D.reading k x (fun y ↦ (s k y).1) z ≠ 0 := by rwa [Ne, reading_eq_zero_iff]
    rw [D.dbarFunction_pencilQuotient_eq_of_le_norm hk hs hrz hz h₀ h₁ h₀' h₁' hR,
      D.delFunction_pencilQuotient_eq_of_le_norm hk hs hrz hz h₀ h₁ h₀' h₁' hR]
    exact hreg _ hfar hne
  · have hR : D.reading k x (fun y ↦ ((s k y).swap).1) z ≠ 0 := by
      rwa [Ne, reading_eq_zero_iff]
    rw [D.dbarFunction_pencilQuotient_eq_of_le_norm hk hs' hrz hz h₁ h₀ h₁' h₀' hR,
      D.delFunction_pencilQuotient_eq_of_le_norm hk hs' hrz hz h₁ h₀ h₁' h₀' hR]
    exact hreg' _ hfar hne

end RescaledUnitaryCharts

end SymplecticGeometry

end
