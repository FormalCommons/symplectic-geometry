/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The coorientations of the stable manifolds against Tau Ceti's normal coordinates

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a Morse
function for which the negative gradient `-∇f` is an adapted pseudo-gradient, with proof `hX`.
At a critical point `q`, a Morse chart `φ` in which `-∇f` is linear gives Tau Ceti's normal
coordinates `hX.stableNormal φ z` of the stable manifold `W^s(q)` at each of its points `z`: a
linear map onto the coordinates of negative weight `V⁻` of `φ` that vanishes exactly on the
tangent space of `W^s(q)`. This file shows that the coorientations
`SymplecticGeometry.stableCoorientation` of `W^s(q)`, built from the negative gradient flow and a
slice chart alone, are those that the normal coordinates carry to an orientation of `V⁻`, when
the orientation of the unstable tangent space at `q` is the one that
`SymplecticGeometry.unstableTangentChartEquiv` matches with it.

## Main declarations

* `SymplecticGeometry.stableSetNormalEquiv`: the normal coordinates at a point `z` of `W^s(q)`, as
  a linear isomorphism from the normal space of `W^s(q)` at `z` onto `V⁻`;
* `SymplecticGeometry.mfderivQuotientEquiv_trans_stableSetNormalEquiv`: the map that the flow
  induces on the normal spaces multiplies the normal coordinates by `e^t`, and
  `SymplecticGeometry.orientation_map_mfderivQuotientEquiv_stableSetNormalEquiv_symm`, its form for
  orientations;
* `SymplecticGeometry.unstableTangentEquivQuotientStable_trans_stableSetNormalEquiv`: at `q`, the
  normal coordinates restrict to `SymplecticGeometry.unstableTangentChartEquiv` on the unstable
  tangent space;
* `SymplecticGeometry.orientation_map_stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv`:
  read in `SymplecticGeometry.stableSliceChart`, the normal coordinates at a point of the local
  stable disc and at `q` induce the same map on orientations;
* `SymplecticGeometry.orientation_map_stableSetNormalEquiv_stableCoorientation`: the comparison,
  for any adapted pseudo-gradient whose flow is the negative gradient flow;
* `TauCeti.IsAdaptedPseudoGradient.orientation_map_stableSetNormalEquiv_stableCoorientation`: the
  comparison for any proof that `-∇f` is adapted and any `TauCeti.MorseOrientation`;
* `SymplecticGeometry.orientation_map_stableSetNormalEquiv_stableCoorientation_of_isEuclidean`: the
  case of a metric that is Euclidean in a Morse chart at each critical point.

## Implementation notes

No step assumes that the Morse chart is Euclidean or that it flattens `W^s(q)` on a whole ball.
The coorientation is read in the slice chart `e = SymplecticGeometry.stableSliceChart` of
`Morse/Gradient/Orientation/Stable.lean`, after flowing the point close to `q`. Near `q`, `0` is a
time of linear forward flow of the points of `W^s(q)`
(`TauCeti.IsAdaptedPseudoGradient.exists_isOpen_forall_zero_mem_linearForwardTimes`), so there the
normal coordinates are the coordinates of negative weight of the derivative of the Morse chart
(`TauCeti.IsAdaptedPseudoGradient.stableNormal_apply_of_zero_mem`), and read in `e` they are those
of the derivative of the transition map `e⁻¹ ≫ φ`, which is continuous. On the local stable disc,
the points of the slice of norm-distance less than `ρ` from `e q`, a convex set, these maps,
restricted to a complement of the slice, form a continuous family of injective maps, and
`Orientation.map_eq_map_of_continuous` compares a point of the disc with `q`. Points further out
on `W^s(q)` are flowed into the disc: the flow multiplies the normal coordinates by a positive
scalar (`TauCeti.IsAdaptedPseudoGradient.stableNormal_mfderiv_flow`) and carries the
coorientations to each other (`SymplecticGeometry.stableCoorientation_eq`,
`SymplecticGeometry.map_stableCoorientationAt` and
`SymplecticGeometry.stableSliceOrientation_eq_map_map`). The comparison uses Tau Ceti's normal
coordinates only through `TauCeti.IsAdaptedPseudoGradient.stableNormal_apply_of_zero_mem`,
`TauCeti.IsAdaptedPseudoGradient.stableNormal_mfderiv_flow`,
`TauCeti.IsAdaptedPseudoGradient.stableNormal_eq_zero_iff` and
`TauCeti.IsAdaptedPseudoGradient.surjective_stableNormal_of_mem`. This follows the argument of
`SymplecticGeometry.unstableSetOrientation_eq_map_unstableSetFrameEquiv`
(`Morse/Gradient/Orientation/Adapted/Unstable.lean`), with the normal coordinates in place of the
unstable frame and the slice chart in place of a box chart.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (coorientations of the stable manifolds).
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (hXg : hX.flow = negGradientFlow g hf) {q : M}
  {φ : MorseChart E f q}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))

variable (hX φ) in
/-- Tau Ceti's normal coordinates at `y`, as a linear map on the model space, the type of the
spans of tangent cones. -/
private noncomputable def stableNormalModel (y : M) : E →ₗ[ℝ] ({i // φ.weight i < 0} → ℝ) where
  toFun v := hX.stableNormal φ y v
  map_add' := map_add (hX.stableNormal φ y)
  map_smul' := map_smul (hX.stableNormal φ y)

include hXg hφ in
/-- At a point `y` of the stable set of `q` for the negative gradient flow, the kernel of Tau
Ceti's normal coordinates is the span of the tangent cone of the stable set at `y`. -/
private theorem ker_stableNormal_eq_span_mtangentConeAt {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) :
    LinearMap.ker (stableNormalModel hX φ y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y) := by
  ext v
  rw [LinearMap.mem_ker, ← hXg]
  exact IsAdaptedPseudoGradient.stableNormal_eq_zero_iff hφ (hXg ▸ hy) v

include hXg hφ in
/-- **The normal coordinates as an isomorphism on the normal space of the stable manifold.**
For an adapted pseudo-gradient `X` whose flow is the negative gradient flow of `f`, a Morse chart
`φ` at `q` in which `X` is linear, and a point `y` of the stable set of `q`, Tau Ceti's normal
coordinates `hX.stableNormal φ y`, which vanish exactly on the span of the tangent cone of the
stable set at `y`, as a linear isomorphism from the quotient by that span onto the coordinates
of negative weight of `φ`. -/
noncomputable def stableSetNormalEquiv {y : M} (hy : y ∈ (negGradientFlow g hf).stableSet q) :
    (TangentSpace 𝓘(ℝ, E) y ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y)) ≃ₗ[ℝ]
      ({i // φ.weight i < 0} → ℝ) :=
  (Submodule.quotEquivOfEq _ _
    (ker_stableNormal_eq_span_mtangentConeAt g hf hXg hφ hy).symm).trans
    ((stableNormalModel hX φ y).quotKerEquivOfSurjective
      (IsAdaptedPseudoGradient.surjective_stableNormal_of_mem hφ (hXg ▸ hy)))

/-- The value of `SymplecticGeometry.stableSetNormalEquiv` on the class of a tangent vector is
its normal coordinates. -/
@[simp]
theorem stableSetNormalEquiv_mk {y : M} (hy : y ∈ (negGradientFlow g hf).stableSet q)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    stableSetNormalEquiv g hf hXg hφ hy (Submodule.Quotient.mk v) = hX.stableNormal φ y v :=
  (rfl)

/-- **The flow carries the normal coordinates.** The map that the time-`t` map of the negative
gradient flow induces from the normal space of the stable set of `q` at `y` to the one at its image
(`Flow.mfderivQuotientEquiv`), followed by the normal coordinates there, is `e^t` times the
normal coordinates at `y`. -/
theorem mfderivQuotientEquiv_trans_stableSetNormalEquiv {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) (t : ℝ) :
    (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
        (Flow.isInvariant_stableSet _ q) t rfl).trans
      (stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy)) =
      (stableSetNormalEquiv g hf hXg hφ hy).trans
        (LinearEquiv.smulOfNeZero ℝ _ (Real.exp t) (Real.exp_pos t).ne') := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearForwardTimes hφ (hXg ▸ hy)).exists
  refine LinearEquiv.ext fun v ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  have h := IsAdaptedPseudoGradient.stableNormal_mfderiv_flow (hX := hX) hφ hT t v
  rw [hXg] at h
  exact (congrArg (stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy))
    (Flow.mfderivQuotientEquiv_mk _ _ _ t rfl v)).trans h

/-- **The flow carries the orientations read by the normal coordinates.** The map that the time-`t`
map of the negative gradient flow induces on the normal spaces of the stable set of `q` sends the
orientation that the inverse of the normal coordinates at `y` carries from an orientation `o` of
the coordinates of negative weight to the one that the inverse of the normal coordinates at the
image of `y` carries from `o`. -/
@[simp]
theorem orientation_map_mfderivQuotientEquiv_stableSetNormalEquiv_symm {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) (t : ℝ) {ι : Type*} [Finite ι]
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) ι) :
    Orientation.map ι (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
        one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl)
        (Orientation.map ι (stableSetNormalEquiv g hf hXg hφ hy).symm o) =
      Orientation.map ι
        (stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy)).symm o := by
  set N := stableSetNormalEquiv g hf hXg hφ hy
  set N' := stableSetNormalEquiv g hf hXg hφ (Flow.isInvariant_stableSet _ q t hy)
  set F := Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl
  have he := mfderivQuotientEquiv_trans_stableSetNormalEquiv g hf hXg hφ hy t
  have he' : N.symm.trans F =
      (LinearEquiv.smulOfNeZero ℝ _ (Real.exp t) (Real.exp_pos t).ne').trans N'.symm := by
    refine LinearEquiv.ext fun c ↦ N'.injective ?_
    have h := LinearEquiv.congr_fun he (N.symm c)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h]
  rw [← Orientation.map_trans, he', Orientation.map_trans,
    Orientation.map_smulOfNeZero_of_pos _ (Real.exp_pos t)]

include hXg hφ in
/-- At `q`, the normal coordinates, restricted to the unstable tangent space through
`SymplecticGeometry.unstableTangentEquivQuotientStable`, are
`SymplecticGeometry.unstableTangentChartEquiv`: both read the coordinates of negative weight in
the Morse chart. -/
theorem unstableTangentEquivQuotientStable_trans_stableSetNormalEquiv
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hqq : q ∈ (negGradientFlow g hf).stableSet q) :
    (unstableTangentEquivQuotientStable g hf hq).trans (stableSetNormalEquiv g hf hXg hφ hqq) =
      unstableTangentChartEquiv g hf hq φ := by
  refine LinearEquiv.ext fun v ↦ ?_
  have h1 := congrArg (stableSetNormalEquiv g hf hXg hφ hqq)
    (unstableTangentEquivQuotientStable_apply g hf hq v)
  exact h1.trans ((IsAdaptedPseudoGradient.stableNormal_apply_of_zero_mem hφ
    (IsAdaptedPseudoGradient.mem_linearForwardTimes_self (hX := hX)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) 0) _).trans
    (unstableTangentChartEquiv_apply g hf hq φ v).symm)

include hXg hφ in
/-- Read in `SymplecticGeometry.stableSliceChart g hf hq` at a point `y` of the stable set which
has `0` as a time of linear forward flow, the normal coordinates are the coordinates of negative
weight of the derivative of the transition map from that chart to the Morse chart. -/
private theorem stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv_mk
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q) {y : M}
    (hye : y ∈ (stableSliceChart g hf hq).source) (hy : y ∈ (negGradientFlow g hf).stableSet q)
    (hy0 : 0 ∈ hX.linearForwardTimes φ y) (c : E) :
    ((stableSliceQuotientEquiv g hf hq hye hy).symm.trans (stableSetNormalEquiv g hf hXg hφ hy))
        (Submodule.Quotient.mk c) =
      φ.negativeCoord (fderiv ℝ ((stableSliceChart g hf hq).symm.trans φ.toChart)
        (stableSliceChart g hf hq y) c) := by
  have he := stableSliceChart_mem_maximalAtlas g hf hq
  let e := stableSliceChart g hf hq
  set v := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse c
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v = c :=
    (isInvertible_mfderiv_chart he hye).self_apply_inverse c
  have hmk : (Submodule.Quotient.mk c : E ⧸ stableSlice g hf hq) =
      stableSliceQuotientEquiv g hf hq hye hy (Submodule.Quotient.mk v) := by
    rw [stableSliceQuotientEquiv_mk, hv]
    -- the two classes are taken in `E ⧸ stableSlice g hf hq` with the module structures of `E`
    -- and of `TangentSpace 𝓘(ℝ, E) y`, which agree only up to unfolding
    rfl
  have hφe : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y =
      (fderiv ℝ (e.symm.trans φ.toChart) (e y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y) :=
    mfderiv_eq_fderiv_comp_of_eqOn he
      (fun z hz ↦ congrArg φ.toChart (e.left_inv hz).symm) hye
  rw [LinearEquiv.trans_apply, hmk]
  refine (congrArg (stableSetNormalEquiv g hf hXg hφ hy)
    ((stableSliceQuotientEquiv g hf hq hye hy).symm_apply_apply _)).trans ?_
  refine (stableSetNormalEquiv_mk g hf hXg hφ hy v).trans ?_
  rw [IsAdaptedPseudoGradient.stableNormal_apply_of_zero_mem hφ hy0, hφe]
  exact congrArg (fun u ↦ φ.negativeCoord (fderiv ℝ (e.symm.trans φ.toChart) (e y) u)) hv

/-- A point of the slice of `SymplecticGeometry.stableSliceChart g hf hq` in a ball as in
`SymplecticGeometry.orientation_map_stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv` lies
in the target of the chart, reads a point of the stable set that has `0` as a time of linear
forward flow, and lies in the source of the transition map to the Morse chart. -/
private theorem mem_stableSlice_ball_aux (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    {ρ : ℝ} (hρ : ∀ v ∈ Metric.ball (stableSliceChart g hf hq q) ρ,
      v ∈ (stableSliceChart g hf hq).target ∧
        ((stableSliceChart g hf hq).symm v ∈ (negGradientFlow g hf).stableSet q →
          0 ∈ hX.linearForwardTimes φ ((stableSliceChart g hf hq).symm v)))
    {x : E} (hxS : x ∈ stableSlice g hf hq) (hxρ : x ∈ Metric.ball (stableSliceChart g hf hq q) ρ) :
    x ∈ (stableSliceChart g hf hq).target ∧
      (stableSliceChart g hf hq).symm x ∈ (negGradientFlow g hf).stableSet q ∧
      0 ∈ hX.linearForwardTimes φ ((stableSliceChart g hf hq).symm x) ∧
      x ∈ ((stableSliceChart g hf hq).symm.trans φ.toChart).source := by
  set e := stableSliceChart g hf hq
  have hxt := (hρ x hxρ).1
  have hxW : e.symm x ∈ (negGradientFlow g hf).stableSet q :=
    (isSliceChart_iff.1 (isSliceChart_stableSliceChart g hf hq) _ (e.map_target hxt)).2
      (by rw [e.right_inv hxt]; exact hxS)
  have h0 := (hρ x hxρ).2 hxW
  have h := ((hX.mem_linearForwardTimes φ).1 h0).1
  rw [Flow.map_zero_apply] at h
  exact ⟨hxt, hxW, h0, hxt, h⟩

include hXg hφ in
/-- **The normal coordinates in the slice chart.** Let `ρ` be such that the ball of radius `ρ`
about the reading of `q` in `SymplecticGeometry.stableSliceChart g hf hq` lies in the target of
that chart, and that `0` is a time of linear forward flow of each point of the stable set that
it reads there. Then at each point `w` of the stable set read in that ball, the normal
coordinates, composed with the inverse of the reading of the normal space in the chart, carry
each orientation of `E ⧸ stableSlice g hf hq` to the same orientation as at `q`. -/
theorem orientation_map_stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q) {ρ : ℝ}
    (hρ : ∀ v ∈ Metric.ball (stableSliceChart g hf hq q) ρ,
      v ∈ (stableSliceChart g hf hq).target ∧
        ((stableSliceChart g hf hq).symm v ∈ (negGradientFlow g hf).stableSet q →
          0 ∈ hX.linearForwardTimes φ ((stableSliceChart g hf hq).symm v)))
    {w : M} (hwe : w ∈ (stableSliceChart g hf hq).source)
    (hw : w ∈ (negGradientFlow g hf).stableSet q)
    (hwρ : stableSliceChart g hf hq w ∈ Metric.ball (stableSliceChart g hf hq q) ρ)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ (E ⧸ stableSlice g hf hq))
    (o : Orientation ℝ (E ⧸ stableSlice g hf hq) ι) :
    Orientation.map ι ((stableSliceQuotientEquiv g hf hq hwe hw).symm.trans
        (stableSetNormalEquiv g hf hXg hφ hw)) o =
      Orientation.map ι ((stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq)
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)).symm.trans
        (stableSetNormalEquiv g hf hXg hφ
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints))) o := by
  set e := stableSliceChart g hf hq
  have hqe : q ∈ e.source := mem_stableSliceChart_source g hf hq
  have hqq := self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints
  have hslice := isSliceChart_iff.1 (isSliceChart_stableSliceChart g hf hq)
  set Tr := e.symm.trans φ.toChart
  have hTr : ContinuousOn (fderiv ℝ Tr) Tr.source :=
    ContDiffOn.continuousOn_fderiv_of_isOpen (contDiffOn_symm_trans_of_mem_maximalAtlas
      (stableSliceChart_mem_maximalAtlas g hf hq)
      (IsManifold.maximalAtlas_subset_of_le (by simp) φ.mem_maximalAtlas)) Tr.open_source le_rfl
  -- The local stable disc, read in the chart.
  set D : Set E := (stableSlice g hf hq : Set E) ∩ Metric.ball (e q) ρ
  have hD {x : E} (hx : x ∈ D) := mem_stableSlice_ball_aux g hf hq hρ hx.1 hx.2
  -- A complement of the slice stands for the quotient.
  obtain ⟨K, hK⟩ := (stableSlice g hf hq).exists_isCompl
  set P := Submodule.quotientEquivOfIsCompl (stableSlice g hf hq) K hK
  let Lf (x : D) : K →L[ℝ] ({i // φ.weight i < 0} → ℝ) :=
    (LinearMap.toContinuousLinearMap φ.negativeCoord).comp ((fderiv ℝ Tr x).comp K.subtypeL)
  have hLf : Continuous Lf :=
    continuous_const.clm_comp ((hTr.comp_continuous continuous_subtypeVal
      fun x ↦ (hD x.property).2.2.2).clm_comp continuous_const)
  have hLf_apply (x : D) (c : K) : Lf x c = φ.negativeCoord (fderiv ℝ Tr x c) := rfl
  have hq0 : 0 ∈ hX.linearForwardTimes φ q :=
    IsAdaptedPseudoGradient.mem_linearForwardTimes_self (hX := hX)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) 0
  have hw0 : 0 ∈ hX.linearForwardTimes φ w := by
    have h := (hρ _ hwρ).2 (by rw [e.left_inv hwe]; exact hw)
    rwa [e.left_inv hwe] at h
  have hqD : e q ∈ D := ⟨(hslice q hqe).1 hqq, Metric.mem_ball_self (Metric.pos_of_mem_ball hwρ)⟩
  have hwD : e w ∈ D := ⟨(hslice w hwe).1 hw, hwρ⟩
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1
    ((Submodule.convex (stableSlice g hf hq)).inter (convex_ball _ ρ)).isPreconnected
  -- At a point of the disc, `Lf` is the normal coordinates read in the chart, on `K`.
  have hLf_eq {y : M} (hye : y ∈ e.source) (hyW : y ∈ (negGradientFlow g hf).stableSet q)
      (hy0 : 0 ∈ hX.linearForwardTimes φ y) (hyD : e y ∈ D) :
      (Lf ⟨e y, hyD⟩ : K →ₗ[ℝ] _) = (P.symm.trans
        ((stableSliceQuotientEquiv g hf hq hye hyW).symm.trans
          (stableSetNormalEquiv g hf hXg hφ hyW))).toLinearMap := LinearMap.ext fun c ↦ by
    rw [ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      Submodule.quotientEquivOfIsCompl_symm_apply,
      stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv_mk g hf hXg hφ hq hye hyW hy0 c,
      hLf_apply]
  have hinj (x : D) : Function.Injective (Lf x) := by
    obtain ⟨hxt, hyW, h0, -⟩ := hD x.property
    have hye := e.map_target hxt
    have hyD : e (e.symm x) ∈ D := by rw [e.right_inv hxt]; exact x.property
    have h := congrArg DFunLike.coe (hLf_eq hye hyW h0 hyD)
    rw [ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap] at h
    rw [show x = ⟨e (e.symm x), hyD⟩ from Subtype.ext (e.right_inv hxt).symm, h]
    exact LinearEquiv.injective _
  have h := Orientation.map_eq_map_of_continuous hLf hinj (hLf_eq hqe hqq hq0 hqD)
    (hLf_eq hwe hw hw0 hwD) (hι.trans P.finrank_eq) (Orientation.map ι P o)
  simp only [Orientation.map_trans, Orientation.map_symm_map] at h ⊢
  exact h.symm

/-- **The coorientations of a stable manifold are those of the normal coordinates.** Let `X` be an
adapted pseudo-gradient of `f` whose flow is the negative gradient flow, `q` a nondegenerate
critical point, `φ` a Morse chart at `q` in which `X` is linear, and `o` an orientation of the
coordinates of negative weight of `φ`. Orient `unstableTangent g hf q` by the image of `o` under
the inverse of `SymplecticGeometry.unstableTangentChartEquiv`. Then at every point `z` of the
stable set of `q`, the normal coordinates `hX.stableNormal φ z`, read on the normal space of the
stable set, carry the coorientation `SymplecticGeometry.stableCoorientation` to `o`. -/
theorem orientation_map_stableSetNormalEquiv_stableCoorientation
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).stableSet q) :
    Orientation.map _ (stableSetNormalEquiv g hf hXg hφ hz)
        (stableCoorientation g hf hq
          (Orientation.map _ (unstableTangentChartEquiv g hf hq φ).symm o) hz) = o := by
  set e := stableSliceChart g hf hq
  have hqe : q ∈ e.source := mem_stableSliceChart_source g hf hq
  have hqq := self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints
  obtain ⟨S, hSo, hqS, hS⟩ := hX.exists_isOpen_forall_zero_mem_linearForwardTimes hφ
  have hU : e.target ∩ e.symm ⁻¹' S ∈ 𝓝 (e q) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hqe))
      ((e.continuousAt_symm (e.map_source hqe)).preimage_mem_nhds
        (by rw [e.left_inv hqe]; exact hSo.mem_nhds hqS))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hρS : ∀ v ∈ Metric.ball (e q) ρ, v ∈ e.target ∧
      (e.symm v ∈ (negGradientFlow g hf).stableSet q → 0 ∈ hX.linearForwardTimes φ (e.symm v)) :=
    fun v hv ↦ ⟨(hball hv).1, fun h ↦ hS _ (hball hv).2 (hXg ▸ h)⟩
  have hV : e.source ∩ e ⁻¹' Metric.ball (e q) ρ ∈ 𝓝 q :=
    Filter.inter_mem (e.open_source.mem_nhds hqe)
      ((e.continuousAt hqe).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 ((Flow.mem_stableSet.1 hz).eventually hV)
  have hwT := Flow.isInvariant_stableSet _ q T hz
  set N := stableSetNormalEquiv g hf hXg hφ hz
  set Nw := stableSetNormalEquiv g hf hXg hφ hwT
  set Qw := stableSliceQuotientEquiv g hf hq (hT T le_rfl).1 hwT
  set F := Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ q) T rfl
  rw [← Equiv.eq_symm_apply, Orientation.map_symm]
  apply (Orientation.map _ (F.trans Qw)).injective
  rw [stableCoorientation_eq g hf hq _ hz rfl fun u hu ↦ (hT u hu).1, map_stableCoorientationAt,
    Orientation.map_trans, orientation_map_mfderivQuotientEquiv_stableSetNormalEquiv_symm,
    stableSliceOrientation_eq_map_map]
  -- Compare in the chart at `Φ_T z` and at `q`.
  have hC := orientation_map_stableSliceQuotientEquiv_symm_trans_stableSetNormalEquiv g hf hXg hφ
    hq hρS (hT T le_rfl).1 hwT (hT T le_rfl).2
    (by rw [Fintype.card_fin, finrank_quotient_stableSlice])
    (Orientation.map _ (stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq) hqq)
      (Orientation.map _ (stableSetNormalEquiv g hf hXg hφ hqq).symm o))
  have hUq := unstableTangentEquivQuotientStable_trans_stableSetNormalEquiv g hf hXg hφ hq hqq
  simp only [Orientation.map_trans, ← Orientation.map_symm, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply] at hC ⊢
  conv_rhs => rw [← hC, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  congr 1
  rw [← hUq]
  simp only [Orientation.map_symm]
  rw [← Orientation.map_trans]
  congr 2
  apply LinearEquiv.ext
  intro c
  apply (stableSetNormalEquiv g hf hXg hφ hqq).injective
  exact (((unstableTangentEquivQuotientStable g hf hq).trans
    (stableSetNormalEquiv g hf hXg hφ hqq)).apply_symm_apply c).trans
    ((stableSetNormalEquiv g hf hXg hφ hqq).apply_symm_apply c).symm

end SymplecticGeometry

namespace TauCeti.IsAdaptedPseudoGradient

open SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The coorientations of the stable manifolds of an adapted negative gradient.** If `-∇f` is
an adapted pseudo-gradient of the Morse function `f` for the metric `g`, with any proof `hX`, and
`𝔬` is orientation data for it, then at each critical point `q` and each point `z` of the stable
set of `q`, the normal coordinates `hX.stableNormal (𝔬.chart q) z`, read on the normal space of
the stable set, carry the coorientation `SymplecticGeometry.stableCoorientation`, for the
orientation of `unstableTangent g hf q` that `SymplecticGeometry.unstableTangentChartEquiv`
matches with `𝔬.orientation q`, to `𝔬.orientation q`. -/
theorem orientation_map_stableSetNormalEquiv_stableCoorientation
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hfM : IsMorse 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (q : criticalPoints 𝓘(ℝ, E) f)
      {z : M} (hz : z ∈ (negGradientFlow g hf).stableSet q),
      Orientation.map _ (stableSetNormalEquiv g hf (hX.flow_eq_negGradientFlow hf)
          (𝔬.coord_mfderiv_chart q) hz)
        (stableCoorientation g hf
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
            (𝔬.chart q)).symm (𝔬.orientation q))
          hz) =
        𝔬.orientation q := by
  intro hX 𝔬 q z hz
  exact SymplecticGeometry.orientation_map_stableSetNormalEquiv_stableCoorientation g hf
    (hX.flow_eq_negGradientFlow hf) (𝔬.coord_mfderiv_chart q) _ (𝔬.orientation q) hz

end TauCeti.IsAdaptedPseudoGradient

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The coorientations of the stable manifolds for a metric Euclidean in Morse charts.** If the
metric `g` is Euclidean in a Morse chart at each critical point of the smooth Morse function `f`,
then `-∇f` is an adapted pseudo-gradient (`TauCeti.isAdaptedPseudoGradient_neg_mgradient`), and
for orientation data `𝔬` of it, at each critical point `q` and each point `z` of the stable set
of `q`, the normal coordinates in the Morse chart `𝔬.chart q`, read on the normal space of the
stable set, carry the coorientation `SymplecticGeometry.stableCoorientation`, for the orientation
of `unstableTangent g hf₂ q` that `SymplecticGeometry.unstableTangentChartEquiv` matches with
`𝔬.orientation q`, to `𝔬.orientation q`. -/
theorem orientation_map_stableSetNormalEquiv_stableCoorientation_of_isEuclidean
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfM : IsMorse 𝓘(ℝ, E) f)
    (hφ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : MorseChart E f x, φ.IsEuclidean) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (q : criticalPoints 𝓘(ℝ, E) f)
      {z : M} (hz : z ∈ (negGradientFlow g hf₂).stableSet q),
      Orientation.map _ (stableSetNormalEquiv g hf₂
          ((isAdaptedPseudoGradient_neg_mgradient hf hφ).flow_eq_negGradientFlow hf₂)
          (𝔬.coord_mfderiv_chart q) hz)
        (stableCoorientation g hf₂
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf₂
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
            (𝔬.chart q)).symm (𝔬.orientation q))
          hz) =
        𝔬.orientation q :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  TauCeti.IsAdaptedPseudoGradient.orientation_map_stableSetNormalEquiv_stableCoorientation hf₂ hfM
    (isAdaptedPseudoGradient_neg_mgradient hf hφ)

end SymplecticGeometry

end
