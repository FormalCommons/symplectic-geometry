/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FrameChange
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledDist
import SymplecticGeometry.Analysis.SpecialFunctions.Gaussian.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance

/-!
# Sections extended by zero from a rescaled unitary chart

Let `D` be rescaled unitary charts, `k ≥ k₀` a power and `x` a point. A complex function `f` on
`StdSpace ι` defines a section of `PowerBundle P k`, `D.sectionOfReading k x f`: at a point of the
source of `D.chart k x` whose image `z` lies in the ball `B` of radius `ρ₀ * √k`, it is the class
of the frame `D.frame k x` and of `f z`, and it is zero elsewhere. Its reading in the chart at `x`
is `f` on `B`. The peak sections of Donaldson's construction are built this way from cut-off
Gaussians.

When the closed support of `f` lies in `B`, it is compact, and the section vanishes outside its
image `K` under the inverse of the chart, a compact and so, in a Hausdorff `M`, closed set. So at a
point `y ∉ K` its readings and `∂̄` readings in the chart at `y` vanish near `0`, and so do all its
jet norms at `y`. At a point `y ∈ K`, the image `z` of `y` under the chart at `x` lies in `B`,
where the reading at `x` is `f`; so the reading at `y` is `C^n` at `0` when `f` is `C^n` on `B`,
since smoothness of a reading at `z` moves to the centre of the chart at `y`
(`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_chart_symm_zero`). So, when `f`
is moreover smooth on `B`, the readings at every point are smooth at `0`, and so are, on a
boundaryless manifold, the `∂̄` readings
(`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_dbarReading`): this is the smoothness that
`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic` asks for.

For a family `f k` of `C^r` functions supported, for every `ε > 0` and large `k`, in balls of
radius `ε * √k` (as balls of radius `2 * k ^ (1 / 6)` are,
`Real.eventually_mul_rpow_one_sixth_lt_mul_sqrt`), with `r`-jet norms bounded by a polynomial in
`‖z‖` times `exp (-c * ‖z‖ ^ 2)` uniformly in `k`, the `r`-jet norms of the sections extended by
zero decay like Gaussians in the rescaled distance
`d_k(x, y) = √(2π k) · d_g(x, y)` for the metric `g_J`. At a point `y = (D.chart k x)⁻¹ z` of
the image of the support, the change of chart
(`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_le_of_chart_change`) bounds the jet norm at
`y` by a polynomial in `d_k(x, y)` times the jet norm of `f k` at `z`, and `d_k(x, y)` and
`‖z‖` are comparable
(`SymplecticGeometry.RescaledUnitaryCharts.rescaledEDist_symm_mem_Icc`), which turns
the Gaussian bound in `‖z‖` into one in `d_k(x, y)`
(`Real.one_add_pow_mul_exp_neg_mul_sq_le_of_le_mul`); elsewhere
the jet norm vanishes. Conversely, a point at rescaled distance less than `1 / √2` from `x` has a
coordinate of norm less than `1` in the chart at `x`, for large `k`
(`SymplecticGeometry.RescaledUnitaryCharts.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt`),
so a lower bound on `f k` on the unit ball bounds the section from below near `x`.

The `∂̄` reading of a section in the chart at `x` is the antilinear part of its connection reading
`L` for `J_{k,x}`, the structure `J` read in the chart, while the model `∂̄`
(`SymplecticGeometry.modelDbar`) of its reading is the antilinear part of the same `L` for
`J₀ = stdComplexStructure ι`; the two differ by `(i / 2) L ∘ (J_{k,x} - J₀)`
(`SymplecticGeometry.modelDbarWith_eq_add`), whose `r`-jets are at most a constant times
`1 + ‖z‖`, the `r`-jet norm of `J_{k,x} - J₀` and the `(r + 1)`-jet norm of the reading
(`SymplecticGeometry.exists_jetNormAt_modelDbarWith_sub_le`). On the ball of radius `ρ₀ * √k`,
the jets of `J_{k,x} - J₀` are of size `(1 + ‖z‖) / √k`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_sub_le`), so the
`r`-jet norm of the `∂̄` reading is at most that of the model `∂̄` plus
`C * (1 + ‖z‖) ^ 2 / √k` times the `(r + 1)`-jet norm of the reading, with `C` independent of
`k`, `x` and the section.

Combined with the change of chart for `∂̄`
(`SymplecticGeometry.RescaledUnitaryCharts.dbarJetNorm_le_of_chart_change`) and the comparison of
`d_k(x, y)` with `‖z‖`, this gives the Gaussian decay of the `∂̄` jet norms of the sections
extended by zero, with a factor `k ^ (-1 / 2)`, for families `f k` with Gaussian jet bounds
whose model `∂̄` has Gaussian bounds with that factor.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts.sectionOfReading`: the section extended by zero.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.reading_sectionOfReading`: its reading in the chart
  at `x` is `f` on `B`.
* `SymplecticGeometry.RescaledUnitaryCharts.jetNorm_sectionOfReading_eq_zero` and
  `SymplecticGeometry.RescaledUnitaryCharts.dbarJetNorm_sectionOfReading_eq_zero`: its jet norms
  vanish away from the image of the support of `f`, in particular at the points at infinite
  rescaled extended distance from `x`
  (`RescaledUnitaryCharts.jetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top` and
  `RescaledUnitaryCharts.dbarJetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top`).
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_sectionOfReading` and
  `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_dbarReading_sectionOfReading`: for `f`
  with closed support in `B` and `C^n` there (`C^(n + 1)` for `∂̄`), its readings (`∂̄`
  readings) at every point are `C^n` at the centre; for smooth `f`, both are smooth
  (`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_and_dbarReading_sectionOfReading`).
* `SymplecticGeometry.RescaledUnitaryCharts.le_mul_one_add_pow_mul_exp_of_forall_symm_le`: a
  function on `M` vanishing off the image of a set in the comparison ball, with Gaussian bounds
  in `‖z‖` at the points `(D.chart k x).symm z`, has Gaussian bounds in the rescaled distance.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chart_symm_le`: at a
  point of the chart at `x`, the jet norm of the section is at most a polynomial in the rescaled
  distance from `x` times that of `f`, uniformly in `k`, `x` and `f`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_le`: Gaussian decay
  of the jet norms in the rescaled distance from the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_le_norm_sectionOfReading`: the lower bound
  near the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_dbarReading_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_dbarReading_sectionOfReading_le`:
  the `∂̄` reading against the model `∂̄` in the chart at the centre.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_sectionOfReading_le`: Gaussian
  decay of the `∂̄` jet norms, with a factor `k ^ (-1 / 2)`.
* `SymplecticGeometry.RescaledUnitaryCharts.isAsymptoticallyHolomorphic_sectionOfReading`: for
  smooth families with Gaussian jet bounds at every order, whose model `∂̄` has such bounds with a
  factor `k ^ (-1 / 2)`, the sections extended by zero form an asymptotically holomorphic
  sequence, for any sequence of centres.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002].
-/

public section

open scoped Manifold ContDiff Topology Nat
open TauCeti Metric Bundle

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

/-! ### The section extended by zero -/

open Classical in
/-- The **section extended by zero** from a function `f` on the chart centred at `x`: at a point
`y` of the source of `D.chart k x` whose image lies in the ball of radius `ρ₀ * √k`, the class of
the frame `D.frame k x y` and of `f (D.chart k x y)`; zero at every other point. For `k₀ ≤ k`, its
reading in the chart at `x` is `f` on that ball
(`SymplecticGeometry.RescaledUnitaryCharts.reading_sectionOfReading`). -/
noncomputable def sectionOfReading (k : ℕ) (x : M) (f : StdSpace ι → ℂ) :
    Π y, PowerBundle P k y := fun y ↦
  if y ∈ (D.chart k x).source ∧ D.chart k x y ∈ ball (0 : StdSpace ι) (ρ₀ * √k) then
    AssociatedBundle.mk Circle (D.frame k x y)
      ((CharacterLine.toComplex _).symm (f (D.chart k x y)))
  else 0

open Classical in
theorem sectionOfReading_def (k : ℕ) (x : M) (f : StdSpace ι → ℂ) (y : M) :
    D.sectionOfReading k x f y =
      if y ∈ (D.chart k x).source ∧ D.chart k x y ∈ ball (0 : StdSpace ι) (ρ₀ * √k) then
        AssociatedBundle.mk Circle (D.frame k x y)
          ((CharacterLine.toComplex _).symm (f (D.chart k x y)))
      else 0 :=
  (rfl)

theorem sectionOfReading_apply_of_mem {k : ℕ} {x : M} (f : StdSpace ι → ℂ) {y : M}
    (hy : y ∈ (D.chart k x).source) (hyb : D.chart k x y ∈ ball (0 : StdSpace ι) (ρ₀ * √k)) :
    D.sectionOfReading k x f y =
      AssociatedBundle.mk Circle (D.frame k x y)
        ((CharacterLine.toComplex _).symm (f (D.chart k x y))) :=
  by rw [sectionOfReading_def, ite_eq_left ⟨hy, hyb⟩]

theorem sectionOfReading_apply_of_notMem {k : ℕ} {x : M} (f : StdSpace ι → ℂ) {y : M}
    (hy : ¬(y ∈ (D.chart k x).source ∧ D.chart k x y ∈ ball (0 : StdSpace ι) (ρ₀ * √k))) :
    D.sectionOfReading k x f y = 0 := by
  rw [sectionOfReading_def, ite_eq_right hy]

/-- For `k₀ ≤ k` and `z` in the ball of radius `ρ₀ * √k`, the section extended by zero from `f`
is, at `(D.chart k x).symm z`, the class of the frame and of `f z`. -/
theorem sectionOfReading_chart_symm {k : ℕ} (hk : k₀ ≤ k) (x : M) (f : StdSpace ι → ℂ)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k)) :
    D.sectionOfReading k x f ((D.chart k x).symm z) =
      AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((CharacterLine.toComplex _).symm (f z)) := by
  have hzt := D.ball_subset_target hk x hz
  have hz' : D.chart k x ((D.chart k x).symm z) = z := (D.chart k x).right_inv hzt
  rw [D.sectionOfReading_apply_of_mem (y := (D.chart k x).symm z) f ((D.chart k x).map_target hzt)
    (hz'.symm ▸ hz), hz']

/-- For `k₀ ≤ k`, the reading in the chart at `x` of the section extended by zero from `f` is
`f` on the ball of radius `ρ₀ * √k`. -/
theorem reading_sectionOfReading {k : ℕ} (hk : k₀ ≤ k) (x : M) (f : StdSpace ι → ℂ) :
    Set.EqOn (D.reading k x (D.sectionOfReading k x f)) f (ball 0 (ρ₀ * √k)) := fun z hz ↦ by
  rw [reading_def, D.sectionOfReading_chart_symm hk x f hz,
    fibreEquiv_mk, ContinuousLinearEquiv.apply_symm_apply]

/-- For `k₀ ≤ k`, if `f` has modulus at most `b` everywhere, the section extended by zero from `f`
has norm at most `b` everywhere: the frame is unitary. -/
theorem norm_sectionOfReading_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {f : StdSpace ι → ℂ} {b : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ b) (y : M) : ‖D.sectionOfReading k x f y‖ ≤ b := by
  by_cases hy : y ∈ (D.chart k x).source ∧ D.chart k x y ∈ ball (0 : StdSpace ι) (ρ₀ * √k)
  · have h := D.norm_reading k x (D.sectionOfReading k x f) (D.chart k x y)
    rw [PartialDiffeomorph.symm_toPartialEquiv, (D.chart k x).left_inv hy.1,
      D.reading_sectionOfReading hk x f hy.2] at h
    exact h ▸ hf _
  · rw [D.sectionOfReading_apply_of_notMem f hy, norm_zero]
    exact (norm_nonneg _).trans (hf 0)

@[simp]
theorem sectionOfReading_zero (k : ℕ) (x : M) :
    D.sectionOfReading k x (0 : StdSpace ι → ℂ) = 0 := by
  funext y
  rw [sectionOfReading_def]
  split_ifs <;> simp [AssociatedBundle.mk_zero]

@[simp]
theorem sectionOfReading_add (k : ℕ) (x : M) (f g : StdSpace ι → ℂ) :
    D.sectionOfReading k x (f + g) = D.sectionOfReading k x f + D.sectionOfReading k x g := by
  funext y
  simp only [sectionOfReading_def, Pi.add_apply]
  split_ifs <;> simp [AssociatedBundle.mk_add]

@[simp]
theorem sectionOfReading_smul (k : ℕ) (x : M) (c : ℂ) (f : StdSpace ι → ℂ) :
    D.sectionOfReading k x (c • f) = c • D.sectionOfReading k x f := by
  funext y
  simp only [sectionOfReading_def, Pi.smul_apply]
  split_ifs
  · rw [map_smul, AssociatedBundle.mk_smul_scalar]
  · simp

/-- The section extended by zero from `f` vanishes outside the image of the support of `f` under
the inverse of the chart. -/
theorem sectionOfReading_apply_eq_zero_of_notMem_image {k : ℕ} {x : M} {f : StdSpace ι → ℂ} {y : M}
    (hy : y ∉ (D.chart k x).symm '' Function.support f) :
    D.sectionOfReading k x f y = 0 := by
  rw [sectionOfReading_def]
  split_ifs with h
  · have hf : f (D.chart k x y) = 0 := by
      by_contra hf
      exact hy ⟨_, hf, (D.chart k x).left_inv h.1⟩
    simp [hf, AssociatedBundle.mk_zero]
  · rfl

/-! ### Vanishing away from the support -/

/-- Let `k₀ ≤ k` and let the closed support of `f` lie in the ball of radius `ρ₀ * √k`. At a point
`y` outside the image of that support under the inverse of the chart at `x`, the reading in the
chart at `y` of the section extended by zero from `f` vanishes near `0`. -/
theorem reading_sectionOfReading_eventuallyEq_zero [T2Space M] {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    {y : M} (hy : y ∉ (D.chart k x).symm '' tsupport f) :
    D.reading k y (D.sectionOfReading k x f) =ᶠ[𝓝 0] 0 := by
  -- The support of `f` is compact, as a closed subset of a closed ball.
  have hfc : IsCompact (tsupport f) := (isCompact_closedBall 0 _).of_isClosed_subset
    (isClosed_tsupport f) (hfb.trans ball_subset_closedBall)
  have hK := (D.isCompact_chart_symm_image hk x hfc hfb).isClosed
  -- Near `y`, the section agrees with the zero section, whose reading is zero.
  have hzero : ∀ᶠ w in 𝓝 ((D.chart k y).symm 0),
      D.sectionOfReading k x f w = (0 : Π y, PowerBundle P k y) w := by
    rw [D.chart_symm_zero hk y]
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with w hw
    exact D.sectionOfReading_apply_eq_zero_of_notMem_image
      fun h ↦ hw (Set.image_mono (subset_tsupport f) h)
  exact (D.reading_eventuallyEq (D.zero_mem_chart_target hk y) hzero).trans
    (Filter.EventuallyEq.of_eq (D.reading_zero k y))

/-- Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.reading_sectionOfReading_eventuallyEq_zero`, the `∂̄`
reading in the chart at `y` vanishes near `0`. -/
theorem dbarReading_sectionOfReading_eventuallyEq_zero [T2Space M] {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    {y : M} (hy : y ∉ (D.chart k x).symm '' tsupport f) :
    D.dbarReading k y (D.sectionOfReading k x f) =ᶠ[𝓝 0] 0 :=
  (D.dbarReading_eventuallyEq ((D.reading_sectionOfReading_eventuallyEq_zero hk hfb hy).trans
    (Filter.EventuallyEq.of_eq (D.reading_zero k y).symm))).trans
    (Filter.Eventually.of_forall (D.dbarReading_zero k y))

/-- Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.reading_sectionOfReading_eventuallyEq_zero`, the jet
norms at `y` of the section extended by zero vanish. -/
theorem jetNorm_sectionOfReading_eq_zero [T2Space M] {k : ℕ} (hk : k₀ ≤ k) (r : ℕ) {x : M}
    {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    {y : M} (hy : y ∉ (D.chart k x).symm '' tsupport f) :
    D.jetNorm k r (D.sectionOfReading k x f) y = 0 := by
  rw [jetNorm_def, jetNormAt_congr_of_eventuallyEq r
    (D.reading_sectionOfReading_eventuallyEq_zero hk hfb hy), jetNormAt_zero_fun]

/-- Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.reading_sectionOfReading_eventuallyEq_zero`, the jet
norms at `y` of `∂̄` of the section extended by zero vanish. -/
theorem dbarJetNorm_sectionOfReading_eq_zero [T2Space M] {k : ℕ} (hk : k₀ ≤ k) (r : ℕ) {x : M}
    {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    {y : M} (hy : y ∉ (D.chart k x).symm '' tsupport f) :
    D.dbarJetNorm k r (D.sectionOfReading k x f) y = 0 := by
  rw [dbarJetNorm_def, jetNormAt_congr_of_eventuallyEq r
    (D.dbarReading_sectionOfReading_eventuallyEq_zero hk hfb hy), jetNormAt_zero_fun]

/-! ### Smoothness -/

/-- Let `k₀ ≤ k` and let `f` be `C^n` on the ball of radius `ρ₀ * √k`, with its closed support in
it. Then at every point `y`, the reading in the chart at `y` of the section extended by zero from
`f` is `C^n` at `0`. -/
theorem contDiffAt_reading_sectionOfReading [T2Space M] {n : ℕ∞} {k : ℕ} (hk : k₀ ≤ k) (x : M)
    {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    (hfs : ContDiffOn ℝ n f (ball 0 (ρ₀ * √k))) (y : M) :
    ContDiffAt ℝ n (D.reading k y (D.sectionOfReading k x f)) 0 := by
  by_cases hy : y ∈ (D.chart k x).symm '' tsupport f
  · obtain ⟨z, hz, rfl⟩ := hy
    -- On the ball, the reading in the chart at `x` is `f`, so it is `C^n` at `z`.
    exact D.contDiffAt_reading_chart_symm_zero hk x (hfb hz)
      ((hfs.congr (D.reading_sectionOfReading hk x f)).contDiffAt (isOpen_ball.mem_nhds (hfb hz)))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (D.reading_sectionOfReading_eventuallyEq_zero hk hfb hy)

/-- On a boundaryless manifold, let `k₀ ≤ k` and let `f` be `C^(n + 1)` on the ball of radius
`ρ₀ * √k`, with its closed support in it. Then at every point `y`, the `∂̄` reading in the chart at
`y` of the section extended by zero from `f` is `C^n` at `0`. -/
theorem contDiffAt_dbarReading_sectionOfReading [T2Space M] [I.Boundaryless] {n : ℕ∞} {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {f : StdSpace ι → ℂ}
    (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k)) (hfs : ContDiffOn ℝ (n + 1) f (ball 0 (ρ₀ * √k)))
    (y : M) :
    ContDiffAt ℝ n (D.dbarReading k y (D.sectionOfReading k x f)) 0 := by
  have h := D.contDiffAt_reading_sectionOfReading (n := n + 1) hk x hfb (by exact_mod_cast hfs) y
  exact D.contDiffAt_dbarReading (D.zero_mem_chart_target hk y) (by exact_mod_cast h)

/-- On a boundaryless manifold, let `k₀ ≤ k` and let `f` be smooth on the ball of radius
`ρ₀ * √k`, with its closed support in it. Then at every point `y`, the reading and the `∂̄` reading
in the chart at `y` of the section extended by zero from `f` are smooth at `0`, as
`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic` asks. -/
theorem contDiffAt_reading_and_dbarReading_sectionOfReading [T2Space M] [I.Boundaryless]
    {k : ℕ} (hk : k₀ ≤ k) (x : M) {f : StdSpace ι → ℂ}
    (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k)) (hfs : ContDiffOn ℝ ∞ f (ball 0 (ρ₀ * √k))) (y : M) :
    ContDiffAt ℝ ∞ (D.reading k y (D.sectionOfReading k x f)) 0 ∧
      ContDiffAt ℝ ∞ (D.dbarReading k y (D.sectionOfReading k x f)) 0 :=
  ⟨D.contDiffAt_reading_sectionOfReading hk x hfb hfs y,
    D.contDiffAt_dbarReading_sectionOfReading (n := ⊤) hk x hfb (hfs.of_le (by simp)) y⟩

/-! ### `∂̄` against the model `∂̄` -/

/-- **`∂̄` against the model `∂̄` in the chart at the centre.** On a boundaryless manifold, for
every order `r` there is a constant `C ≥ 0`, independent of `k ≥ k₀`, of the centre `x` and of the
section `s`, such that at every point `z` of the ball of radius `ρ₀ * √k` where the reading `f` of
`s` in the chart at `x` is `C^(r + 1)`, the `r`-jet norm at `z` of the `∂̄` reading of `s` is at
most that of the model `∂̄` of `f` plus `C * (√k)⁻¹ * (1 + ‖z‖) ^ 2` times the `(r + 1)`-jet norm
of `f` at `z`. -/
theorem exists_jetNormAt_dbarReading_le [I.Boundaryless] (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M) (s : Π y, PowerBundle P k y)
      {z : StdSpace ι}, z ∈ ball 0 (ρ₀ * √k) → ContDiffAt ℝ (r + 1 : ℕ) (D.reading k x s) z →
        jetNormAt ℝ r (D.dbarReading k x s) z ≤
          jetNormAt ℝ r (modelDbar (D.reading k x s)) z +
            C * (√k)⁻¹ * (1 + ‖z‖) ^ 2 * jetNormAt ℝ (r + 1) (D.reading k x s) z := by
  set J₀ : StdSpace ι →L[ℝ] StdSpace ι := stdComplexStructureCLM ι
  obtain ⟨A₁, hA₁0, hA₁⟩ := exists_jetNormAt_modelDbarWith_sub_le (ι := ι) r
  obtain ⟨A₂, hA₂0, hA₂⟩ := D.exists_jetNormAt_chartPushforward_sub_le r
  refine ⟨A₁ * A₂, by positivity, fun {k} hk x s z hz hs ↦ ?_⟩
  set g := D.reading k x s
  set JJ := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  have hs' : ContDiffAt ℝ (r + 1) g z := by exact_mod_cast hs
  have hJJ : ContDiffAt ℝ r JJ z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hz)).of_le
      (by exact_mod_cast le_top)
  -- The `∂̄` reading is the model `∂̄` plus the change of structure from `J₀` to `J_{k,x}`.
  set T := fun w ↦ modelDbarWith JJ g w - modelDbarWith (fun _ ↦ J₀) g w
  have heq : D.dbarReading k x s = modelDbar g + T := by
    funext w
    rw [Pi.add_apply, dbarReading_def, modelDbar_def, add_sub_cancel]
  have hM : ContDiffAt ℝ r (modelDbar g) z := by exact_mod_cast contDiffAt_modelDbar (n := r) hs'
  have hT : ContDiffAt ℝ r T z :=
    (contDiffAt_modelDbarWith hJJ hs').sub (contDiffAt_modelDbarWith contDiffAt_const hs')
  rw [heq]
  refine (jetNormAt_add_le hM hT).trans (add_le_add le_rfl ?_)
  refine (hA₁ JJ (fun _ ↦ J₀) g hs hJJ contDiffAt_const).trans ?_
  have : 0 ≤ jetNormAt ℝ (r + 1) g z := jetNormAt_nonneg _ _ _
  have : 0 ≤ jetNormAt ℝ r (fun w ↦ JJ w - J₀) z := jetNormAt_nonneg _ _ _
  calc A₁ * (1 + ‖z‖) * jetNormAt ℝ r (fun w ↦ JJ w - J₀) z * jetNormAt ℝ (r + 1) g z
      ≤ A₁ * (1 + ‖z‖) * (A₂ * (√k)⁻¹ * (1 + ‖z‖)) * jetNormAt ℝ (r + 1) g z := by
        gcongr
        exact hA₂ hk x hz
    _ = A₁ * A₂ * (√k)⁻¹ * (1 + ‖z‖) ^ 2 * jetNormAt ℝ (r + 1) g z := by
        ring

/-- **`∂̄` of sections extended by zero against the model `∂̄`.** On a boundaryless manifold, for
every order `r` there is a constant `C ≥ 0`, independent of `k ≥ k₀`, of the centre `x` and of
`f`, such that at every point `z` of the ball of radius `ρ₀ * √k` where `f` is `C^(r + 1)`, the
`r`-jet norm at `z` of the `∂̄` reading in the chart at `x` of the section extended by zero from
`f` is at most that of the model `∂̄` of `f` plus `C * (√k)⁻¹ * (1 + ‖z‖) ^ 2` times the
`(r + 1)`-jet norm of `f` at `z`. -/
theorem exists_jetNormAt_dbarReading_sectionOfReading_le [I.Boundaryless] (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M) (f : StdSpace ι → ℂ) {z : StdSpace ι},
      z ∈ ball 0 (ρ₀ * √k) → ContDiffAt ℝ (r + 1 : ℕ) f z →
        jetNormAt ℝ r (D.dbarReading k x (D.sectionOfReading k x f)) z ≤
          jetNormAt ℝ r (modelDbar f) z +
            C * (√k)⁻¹ * (1 + ‖z‖) ^ 2 * jetNormAt ℝ (r + 1) f z := by
  obtain ⟨C, hC0, hC⟩ := D.exists_jetNormAt_dbarReading_le r
  refine ⟨C, hC0, fun {k} hk x f z hz hf ↦ ?_⟩
  -- Near `z`, the reading of the section is `f`.
  have heq : D.reading k x (D.sectionOfReading k x f) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (D.reading_sectionOfReading hk x f)
  have h := hC hk x (D.sectionOfReading k x f) hz (hf.congr_of_eventuallyEq heq)
  rwa [jetNormAt_congr_of_eventuallyEq r (modelDbar_eventuallyEq heq),
    jetNormAt_congr_of_eventuallyEq (r + 1) heq] at h

/-! ### Gaussian decay and lower bound -/

section RiemannianEDist

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Under the hypotheses of `jetNorm_sectionOfReading_eq_zero`, but with `y` at infinite rescaled
extended distance from `x` in place of `y` outside the image of the support of `f`, the jet norms
at `y` of the section extended by zero vanish. The manifold need not be connected. -/
theorem jetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} (hk : k₀ ≤ k)
    (r : ℕ) {x : M} {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    {y : M} (hy : rescaledEDist I k x y = ⊤) :
    D.jetNorm k r (D.sectionOfReading k x f) y = 0 :=
  D.jetNorm_sectionOfReading_eq_zero hk r hfb fun ⟨z, hz, hzy⟩ ↦
    D.rescaledEDist_chart_symm_ne_top hk x (hfb hz) (by rw [hzy]; exact hy)

/-- Under the hypotheses of `dbarJetNorm_sectionOfReading_eq_zero`, but with `y` at infinite
rescaled extended distance from `x` in place of `y` outside the image of the support of `f`, the
jet norms at `y` of `∂̄` of the section extended by zero vanish. The manifold need not be
connected. -/
theorem dbarJetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} (hk : k₀ ≤ k)
    (r : ℕ) {x : M} {f : StdSpace ι → ℂ} (hfb : tsupport f ⊆ ball 0 (ρ₀ * √k))
    {y : M} (hy : rescaledEDist I k x y = ⊤) :
    D.dbarJetNorm k r (D.sectionOfReading k x f) y = 0 :=
  D.dbarJetNorm_sectionOfReading_eq_zero hk r hfb fun ⟨z, hz, hzy⟩ ↦
    D.rescaledEDist_chart_symm_ne_top hk x (hfb hz) (by rw [hzy]; exact hy)

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Gaussian bounds at chart points give Gaussian decay in the rescaled distance.** Let `M` be
Hausdorff, with a Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `k ≥ k₀`,
and let `ρ₁ ≤ ρ₀` be a comparison radius at `x`. Let `F` be a real function on `M` that vanishes
outside the image under the inverse of the chart at `x` of a set `S` contained in the ball of
radius `ρ₁ * √k`, and such that at every point `(D.chart k x).symm z` with `z ∈ S` it is at most
`B * (1 + d) ^ n * ((1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2))`, with `B, c ≥ 0`, for `d` the rescaled
distance `√(2π k) · d_g(x, (D.chart k x).symm z)`. Then at every point `y`,
`F y ≤ B * max √2 1 ^ N * (1 + d) ^ (n + N) * exp (-(c / √(3 / 2) ^ 2) * d ^ 2)`, for `d` the
rescaled distance `√(2π k) · d_g(x, y)`. -/
theorem le_mul_one_add_pow_mul_exp_of_forall_symm_le [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    {ρ₁ : ℝ} (hρ₁₀ : ρ₁ ≤ ρ₀) {k : ℕ} (hk : k₀ ≤ k) (x : M) (hcmp : D.IsComparisonRadius k x ρ₁)
    {S : Set (StdSpace ι)} (hS : S ⊆ ball 0 (ρ₁ * √k)) {F : M → ℝ} {B c : ℝ} (n N : ℕ)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (h0 : ∀ y ∉ (D.chart k x).symm '' S, F y = 0)
    (hF : ∀ z ∈ S, F ((D.chart k x).symm z) ≤
      B * (1 + rescaledDist I k x ((D.chart k x).symm z)) ^ n *
        ((1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)))
    (y : M) :
    F y ≤ B * max √2 1 ^ N * (1 + rescaledDist I k x y) ^ (n + N) *
      Real.exp (-(c / √(3 / 2) ^ 2) * rescaledDist I k x y ^ 2) := by
  by_cases hy : y ∈ (D.chart k x).symm '' S
  · obtain ⟨z, hzS, rfl⟩ := hy
    have hz := hS hzS
    set d := rescaledDist I k x ((D.chart k x).symm z)
    -- The rescaled distance `d` and `‖z‖` are comparable.
    have hzd : ‖z‖ ≤ √2 * d :=
      D.norm_le_sqrt_two_mul_rescaledDist_symm hg hρ₁₀ hk x hcmp hz
    have hd : 0 ≤ d := rescaledDist_nonneg I k x _
    have hdz : d ≤ √(3 / 2) * ‖z‖ := D.rescaledDist_symm_le hg hρ₁₀ hk x hcmp hz
    have hgz := Real.one_add_pow_mul_exp_neg_mul_sq_le_of_le_mul N hd
      (by positivity : 0 < √(3 / 2)) hc hzd hdz
    calc F ((D.chart k x).symm z)
        ≤ B * (1 + d) ^ n * ((1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) := hF z hzS
      _ ≤ B * (1 + d) ^ n *
            (max √2 1 ^ N * (1 + d) ^ N * Real.exp (-(c / √(3 / 2) ^ 2) * d ^ 2)) := by
          gcongr
      _ = B * max √2 1 ^ N * (1 + d) ^ (n + N) * Real.exp (-(c / √(3 / 2) ^ 2) * d ^ 2) := by
          ring
  · have hd := rescaledDist_nonneg I k x y
    rw [h0 y hy]
    positivity

/-- **Jet norms of a section extended by zero at the points of a chart.** Let `M` be a Hausdorff
boundaryless manifold, let `σ` be compatible with `J`, let `M` carry a Riemannian metric whose
inner product is `⟪u, w⟫ = σ(u, J w)`, and let `α` be a connection form and `ρ₀ > 0`. There is a
radius `ρ` with `0 < ρ ≤ ρ₀` such that for every order `r` there is a constant `C ≥ 0` with the
following property. For all `k ≥ k₀`, all points `x`, every function `f` on `StdSpace ι` and
every `z` in the ball of radius `ρ * √k` at which `f` is `C^r`, the `r`-jet norm at
`y = (D.chart k x)⁻¹ z` of the section extended by zero from `f` in the chart at `x` is at most
`C * (1 + d_k(x, y)) ^ (2 * r)` times the `r`-jet norm of `f` at `z`, for `d_k(x, y)` the
rescaled Riemannian distance `rescaledDist I k x y`. -/
theorem exists_jetNorm_sectionOfReading_chart_symm_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M)
      (f : StdSpace ι → ℂ), ∀ z ∈ ball (0 : StdSpace ι) (ρ * √k), ContDiffAt ℝ r f z →
        D.jetNorm k r (D.sectionOfReading k x f) ((D.chart k x).symm z) ≤
          C * (1 + rescaledDist I k x ((D.chart k x).symm z)) ^ (2 * r) * jetNormAt ℝ r f z := by
  obtain ⟨ρ, hρ, hρρ₀, hchg⟩ := D.jetNorm_le_of_chart_change hg hJ hα hρ₀
  refine ⟨ρ, hρ, hρρ₀, fun r ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hchg r
  refine ⟨C, hC0, fun {k} hk x f z hz hf ↦ ?_⟩
  -- Near `z`, the reading in the chart at `x` is `f`.
  have heq : D.reading k x (D.sectionOfReading k x f) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (ball_subset_ball (by gcongr) hz))
      (D.reading_sectionOfReading hk x f)
  have h := hC hk x z hz (hf.congr_of_eventuallyEq heq)
  rwa [jetNormAt_congr_of_eventuallyEq r heq] at h

/-- **Gaussian decay of sections extended by zero.** Let `M` be a Hausdorff boundaryless manifold,
let `σ` be compatible with `J`, let `M` carry a Riemannian metric whose inner product is
`⟪u, w⟫ = σ(u, J w)`, let `α` be a connection form, `ρ₀ > 0` and `r` an order. Let `f k` be, for
large `k`, `C^r` functions on `StdSpace ι` whose closed supports lie, for every `ε > 0`, in the
ball of radius `ε * √k` for large `k`, with Gaussian `r`-jet bounds uniform in `k`: there are
`A`, `N` and `c > 0` with `jetNormAt ℝ r (f k) z ≤ A * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` for
large `k` and all `z`. Then there are `C`, `N'` and `c' > 0` such that for large `k` and all points
`x` and `y`, the `r`-jet norm at `y` of the section extended by zero from `f k` in the chart at `x`
is at most `C * (1 + d) ^ N' * exp (-c' * d ^ 2)`, for `d` the real number `√(2π k) · d_g(x, y)`,
the rescaled Riemannian distance `rescaledDist I k x y`. -/
theorem exists_jetNorm_sectionOfReading_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ)
    {f : ℕ → StdSpace ι → ℂ} (hfs : ∀ᶠ k in Filter.atTop, ContDiff ℝ r (f k))
    (hfb : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop, tsupport (f k) ⊆ ball 0 (ε * √k))
    (hfg : ∃ A : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k in Filter.atTop, ∀ z,
      jetNormAt ℝ r (f k) z ≤ A * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      D.jetNorm k r (D.sectionOfReading k x (f k)) y ≤
        C * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2) := by
  obtain ⟨ρ, hρ, hρρ₀, hchg⟩ := D.exists_jetNorm_sectionOfReading_chart_symm_le hg hJ hα hρ₀
  obtain ⟨C₁, hC₁0, hC₁⟩ := hchg r
  obtain ⟨ρ₁, hρ₁, hρ₁ρ₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  obtain ⟨A, N, c, hc, hA⟩ := hfg
  set ρ₂ := min ρ ρ₁
  refine ⟨C₁ * max A 0 * max √2 1 ^ N, 2 * r + N, c / √(3 / 2) ^ 2, by positivity, ?_⟩
  filter_upwards [hfs, hfb ρ₂ (lt_min hρ hρ₁), hA, Filter.eventually_ge_atTop k₀]
    with k hfs hball hA hk
  intro x
  have hsub {ρ' : ℝ} (h : ρ₂ ≤ ρ') : ball (0 : StdSpace ι) (ρ₂ * √k) ⊆ ball 0 (ρ' * √k) :=
    ball_subset_ball (by gcongr)
  have hfb₀ : tsupport (f k) ⊆ ball 0 (ρ₀ * √k) :=
    hball.trans (hsub ((min_le_left _ _).trans hρρ₀))
  refine D.le_mul_one_add_pow_mul_exp_of_forall_symm_le hg hρ₁ρ₀ hk x (hcmp hk x)
    (hball.trans (hsub (min_le_right _ _))) (2 * r) N (by positivity) hc.le
    (fun y hy ↦ D.jetNorm_sectionOfReading_eq_zero hk r hfb₀ hy) fun z hz ↦ ?_
  have h1 := hC₁ hk x (f k) z (hsub (min_le_left _ _) (hball hz)) hfs.contDiffAt
  set d := rescaledDist I k x ((D.chart k x).symm z)
  have hd : 0 ≤ d := rescaledDist_nonneg I k x _
  have hJ : jetNormAt ℝ r (f k) z ≤ max A 0 * ((1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :=
    (hA z).trans_eq (mul_assoc _ _ _) |>.trans (by gcongr; exact le_max_left _ _)
  calc D.jetNorm k r (D.sectionOfReading k x (f k)) ((D.chart k x).symm z)
      ≤ C₁ * (1 + d) ^ (2 * r) * jetNormAt ℝ r (f k) z := h1
    _ ≤ C₁ * (1 + d) ^ (2 * r) * (max A 0 * ((1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2))) := by
        gcongr
    _ = C₁ * max A 0 * (1 + d) ^ (2 * r) * ((1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) := by
        ring

/-- **Gaussian decay of `∂̄` of sections extended by zero.** Let `M` be a Hausdorff boundaryless
manifold, let `σ` be compatible with `J`, let `M` carry a Riemannian metric whose inner product
is `⟪u, w⟫ = σ(u, J w)`, let `α` be a connection form, `ρ₀ > 0` and `r` an order. Let `f k` be,
for large `k`, `C^(r + 1)` functions on `StdSpace ι` whose closed supports lie, for every
`ε > 0`, in the ball of radius `ε * √k` for large `k`. Assume Gaussian bounds uniform in `k`:
`jetNormAt ℝ (r + 1) (f k) z ≤ A * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)`, and a bound of this form,
with other constants, times `k ^ (-1 / 2)` for the `r`-jet norm of the model `∂̄` of `f k`.
Then there are `C`, `N'` and `c' > 0` such that for large `k` and all points `x` and `y`, the
`r`-jet norm at `y` of `∂̄` of the section extended by zero from `f k` in the chart at `x` is at
most `C * k ^ (-1 / 2) * (1 + d) ^ N' * exp (-c' * d ^ 2)`, for `d` the real number
`√(2π k) · d_g(x, y)`, the rescaled Riemannian distance `rescaledDist I k x y`. -/
theorem exists_dbarJetNorm_sectionOfReading_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ)
    {f : ℕ → StdSpace ι → ℂ} (hfs : ∀ᶠ k in Filter.atTop, ContDiff ℝ (r + 1) (f k))
    (hfb : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop, tsupport (f k) ⊆ ball 0 (ε * √k))
    (hfg : ∃ A : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k in Filter.atTop, ∀ z,
      jetNormAt ℝ (r + 1) (f k) z ≤ A * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2))
    (hdg : ∃ A : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ z,
      jetNormAt ℝ r (modelDbar (f k)) z ≤
        A * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      D.dbarJetNorm k r (D.sectionOfReading k x (f k)) y ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2) := by
  obtain ⟨ρ, hρ, hρρ₀, hchg⟩ := D.dbarJetNorm_le_of_chart_change hg hJ hα hρ₀
  obtain ⟨C₁, hC₁0, hC₁⟩ := hchg r
  obtain ⟨C₂, hC₂0, hC₂⟩ := D.exists_jetNormAt_dbarReading_sectionOfReading_le r
  obtain ⟨ρ₁, hρ₁, hρ₁ρ₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  -- One Gaussian bound, with constants `A₀`, `N₀` and `c`, for both hypotheses.
  obtain ⟨A₀, hA₀0, N₀, c, hc, hA₀⟩ := Real.exists_le_one_add_pow_mul_exp_neg_mul_sq_and_le
    (l := Filter.atTop) (w := fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ))
    (F := fun k z ↦ jetNormAt ℝ (r + 1) (f k) z)
    (G := fun k z ↦ jetNormAt ℝ r (modelDbar (f k)) z)
    (d := fun _ z ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ by positivity) hfg hdg
  set ρ₂ := min ρ ρ₁
  set N := N₀ + 2
  set A := A₀ + C₂ * A₀
  refine ⟨C₁ * A * max √2 1 ^ N, 2 * r + N, c / √(3 / 2) ^ 2, by positivity, ?_⟩
  filter_upwards [hfs, hfb ρ₂ (lt_min hρ hρ₁), hA₀, Filter.eventually_ge_atTop k₀]
    with k hfs hball hA₀ hk
  intro x y
  have hsub {ρ' : ℝ} (h : ρ₂ ≤ ρ') : ball (0 : StdSpace ι) (ρ₂ * √k) ⊆ ball 0 (ρ' * √k) :=
    ball_subset_ball (by gcongr)
  have hfb₀ : tsupport (f k) ⊆ ball 0 (ρ₀ * √k) :=
    hball.trans (hsub ((min_le_left _ _).trans hρρ₀))
  have h := D.le_mul_one_add_pow_mul_exp_of_forall_symm_le hg hρ₁ρ₀ hk x (hcmp hk x)
    (hball.trans (hsub (min_le_right _ _))) (2 * r) N (by positivity : 0 ≤ C₁ * A *
      (k : ℝ) ^ (-1 / 2 : ℝ)) hc.le
    (fun y hy ↦ D.dbarJetNorm_sectionOfReading_eq_zero hk r hfb₀ hy) (fun z hz ↦ ?_) y
  · exact h.trans_eq (by ring)
  have hz₂ := hball hz
  have hz₀ := hfb₀ hz
  -- On the ball of radius `ρ₀ * √k`, the reading in the chart at `x` is `f k`.
  have heqOn {w : StdSpace ι} (hw : w ∈ ball (0 : StdSpace ι) (ρ₀ * √k)) :
      D.reading k x (D.sectionOfReading k x (f k)) =ᶠ[𝓝 w] f k :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (D.reading_sectionOfReading hk x (f k))
  have hdiff : ∀ᶠ w in 𝓝 z,
      DifferentiableAt ℝ (D.reading k x (D.sectionOfReading k x (f k))) w := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with w hw
    exact ((hfs.differentiable (by simp)) w).congr_of_eventuallyEq (heqOn hw)
  have hdbar : ContDiffAt ℝ r (D.dbarReading k x (D.sectionOfReading k x (f k))) z :=
    D.contDiffAt_dbarReading (D.ball_subset_target hk x hz₀)
      (by exact_mod_cast hfs.contDiffAt.congr_of_eventuallyEq (heqOn hz₀))
  have h1 := hC₁ hk x z (hsub (min_le_left _ _) hz₂) hdiff hdbar
  have h2 := hC₂ hk x (f k) hz₀ (by exact_mod_cast hfs.contDiffAt)
  -- Both terms of the comparison with the model `∂̄` have the Gaussian bound with `N` and `c`.
  set T := (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)
  have e₁ : (1 + ‖z‖) ^ (2 + N₀) * Real.exp (-c * ‖z‖ ^ 2) ≤ T :=
    Real.one_add_pow_mul_exp_neg_mul_sq_le_of_le (norm_nonneg z) (by omega) le_rfl
  have e₂ : (1 + ‖z‖) ^ N₀ * Real.exp (-c * ‖z‖ ^ 2) ≤ T :=
    Real.one_add_pow_mul_exp_neg_mul_sq_le_of_le (norm_nonneg z) (by omega) le_rfl
  have hbz : jetNormAt ℝ r (D.dbarReading k x (D.sectionOfReading k x (f k))) z ≤
      A * (k : ℝ) ^ (-1 / 2 : ℝ) * T :=
    calc _ ≤ jetNormAt ℝ r (modelDbar (f k)) z +
          C₂ * (√k)⁻¹ * (1 + ‖z‖) ^ 2 * jetNormAt ℝ (r + 1) (f k) z := h2
      _ ≤ A₀ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N₀ * Real.exp (-c * ‖z‖ ^ 2) +
          C₂ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ 2 *
            (A₀ * (1 + ‖z‖) ^ N₀ * Real.exp (-c * ‖z‖ ^ 2)) := by
        rw [Real.inv_sqrt_eq_rpow]
        have hA₁z := (hA₀ z).1
        have hA₂z := (hA₀ z).2
        gcongr
      _ = A₀ * (k : ℝ) ^ (-1 / 2 : ℝ) * ((1 + ‖z‖) ^ N₀ * Real.exp (-c * ‖z‖ ^ 2)) +
          C₂ * (k : ℝ) ^ (-1 / 2 : ℝ) *
            (A₀ * ((1 + ‖z‖) ^ (2 + N₀) * Real.exp (-c * ‖z‖ ^ 2))) := by
        ring
      _ ≤ A₀ * (k : ℝ) ^ (-1 / 2 : ℝ) * T + C₂ * (k : ℝ) ^ (-1 / 2 : ℝ) * (A₀ * T) := by
        gcongr
      _ = A * (k : ℝ) ^ (-1 / 2 : ℝ) * T := by ring
  set d := rescaledDist I k x ((D.chart k x).symm z)
  have hd : 0 ≤ d := rescaledDist_nonneg I k x _
  calc D.dbarJetNorm k r (D.sectionOfReading k x (f k)) ((D.chart k x).symm z)
      ≤ C₁ * (1 + d) ^ (2 * r) *
          jetNormAt ℝ r (D.dbarReading k x (D.sectionOfReading k x (f k))) z := h1
    _ ≤ C₁ * (1 + d) ^ (2 * r) * (A * (k : ℝ) ^ (-1 / 2 : ℝ) * T) := by
        gcongr
    _ = C₁ * A * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + d) ^ (2 * r) * T := by ring

/-- **Sections extended by zero from Gaussian families are asymptotically holomorphic.** Let `M`
be a Hausdorff boundaryless manifold, let `σ` be compatible with `J`, let `M` carry a Riemannian
metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, let `α` be a connection form and `ρ₀ > 0`.
Let `f k` be, for large `k`, smooth functions on `StdSpace ι` whose closed supports lie, for every
`ε > 0`, in the ball of radius `ε * √k` for large `k`, and assume that for every order `r`, the
`r`-jet norms of `f k` are at most `A * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` and those of the model
`∂̄` of `f k` at most `A * k ^ (-1 / 2) * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)`, for large `k` and
constants `A`, `N` and `c > 0` depending on `r`. Then for every sequence of centres `x k`, the
sections extended by zero from `f k` in the charts at `x k` form an asymptotically holomorphic
sequence. -/
theorem isAsymptoticallyHolomorphic_sectionOfReading [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {f : ℕ → StdSpace ι → ℂ} (hfs : ∀ᶠ k in Filter.atTop, ContDiff ℝ ∞ (f k))
    (hfb : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop, tsupport (f k) ⊆ ball 0 (ε * √k))
    (hfg : ∀ r : ℕ, ∃ A : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k in Filter.atTop, ∀ z,
      jetNormAt ℝ r (f k) z ≤ A * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2))
    (hdg : ∀ r : ℕ, ∃ A : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ z,
      jetNormAt ℝ r (modelDbar (f k)) z ≤
        A * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2))
    (x : ℕ → M) :
    D.IsAsymptoticallyHolomorphic fun k ↦ D.sectionOfReading k (x k) (f k) := by
  refine (D.isAsymptoticallyHolomorphic_def _).2 ⟨?_, fun r ↦ ?_⟩
  · filter_upwards [hfs, hfb ρ₀ hρ₀, Filter.eventually_ge_atTop k₀] with k hfs hb hk y
    exact D.contDiffAt_reading_and_dbarReading_sectionOfReading hk (x k) hb hfs.contDiffOn y
  have hfs' (n : ℕ) : ∀ᶠ k in Filter.atTop, ContDiff ℝ n (f k) :=
    hfs.mono fun k h ↦ h.of_le (by exact_mod_cast le_top)
  obtain ⟨C₁, N₁, c₁, hc₁, h₁⟩ := D.exists_jetNorm_sectionOfReading_le hg hJ hα hρ₀ r
    (hfs' r) hfb (hfg r)
  obtain ⟨C₂, N₂, c₂, hc₂, h₂⟩ := D.exists_dbarJetNorm_sectionOfReading_le hg hJ hα hρ₀ r
    (by exact_mod_cast hfs' (r + 1)) hfb (hfg (r + 1)) (hdg r)
  -- One Gaussian bound, with constants `C`, `N` and `c`, for both jet norms.
  obtain ⟨C, hC0, N, c, hc, h⟩ := Real.exists_le_one_add_pow_mul_exp_neg_mul_sq_and_le
    (l := Filter.atTop) (w := fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ))
    (F := fun k y ↦ D.jetNorm k r (D.sectionOfReading k (x k) (f k)) y)
    (G := fun k y ↦ D.dbarJetNorm k r (D.sectionOfReading k (x k) (f k)) y)
    (d := fun k y ↦ rescaledDist I k (x k) y) (fun k y ↦ rescaledDist_nonneg I k (x k) y)
    (fun _ ↦ by positivity) ⟨C₁, N₁, c₁, hc₁, h₁.mono fun k h ↦ h (x k)⟩
    ⟨C₂, N₂, c₂, hc₂, h₂.mono fun k h ↦ h (x k)⟩
  refine ⟨C * (N ! / (c / 2) ^ N * Real.exp c), ?_⟩
  filter_upwards [h] with k h y
  set W := (1 + rescaledDist I k (x k) y) ^ N * Real.exp (-c * rescaledDist I k (x k) y ^ 2)
  have hB : C * W ≤ C * (N ! / (c / 2) ^ N * Real.exp c) :=
    mul_le_mul_of_nonneg_left (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hc N) hC0
  have hk : 0 ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  obtain ⟨h₁, h₂⟩ := h y
  constructor
  · calc _ ≤ C * W := h₁.trans_eq (by ring)
      _ ≤ _ := hB
  · calc _ ≤ C * W * (k : ℝ) ^ (-1 / 2 : ℝ) := h₂.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right hB hk

/-- **Lower bound of sections extended by zero near the centre.** Let `M` be Hausdorff, with a
Riemannian metric whose inner product is `⟪u, w⟫ = σ(u, J w)`, and let `ρ₀ > 0`. Let `f k` be
functions on `StdSpace ι` whose norms are at least `b` on the open unit ball, for large `k`. Then
there is `R > 0` such that for large `k`, all points `x`, and all `y` at rescaled distance
`√(2π k) · d_g(x, y)` less than `R` from `x`, the section extended by zero from `f k` in the chart
at `x` has norm at least `b` at `y`. -/
theorem exists_le_norm_sectionOfReading [T2Space M]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hρ₀ : 0 < ρ₀) {f : ℕ → StdSpace ι → ℂ} {b : ℝ}
    (hf : ∀ᶠ k in Filter.atTop, ∀ z : StdSpace ι, ‖z‖ < 1 → b ≤ ‖f k z‖) :
    ∃ R > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      rescaledEDist I k x y < ENNReal.ofReal R →
        b ≤ ‖D.sectionOfReading k x (f k) y‖ := by
  refine ⟨(√2)⁻¹, by positivity, ?_⟩
  filter_upwards [hf, Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₀,
    D.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt hg hρ₀ (√2)⁻¹]
    with k hf hk hk1 hread x y hxy
  obtain ⟨z, hz, hzy⟩ := hread x y hxy
  have hz1 : ‖z‖ < 1 :=
    calc ‖z‖ ≤ √2 * rescaledDist I k x y := hz
      _ < √2 * (√2)⁻¹ := by
        gcongr; exact rescaledDist_lt_of_rescaledEDist_lt_ofReal hxy
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hz₀ : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (hz1.trans hk1)
  rw [← hzy, ← D.norm_reading, D.reading_sectionOfReading hk x (f k) hz₀]
  exact hf z hz1

end RiemannianEDist

end RescaledUnitaryCharts

end SymplecticGeometry

end
