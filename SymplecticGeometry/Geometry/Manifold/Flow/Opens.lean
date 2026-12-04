/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Order.Interval.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Basic

/-!
# Flows on open submanifolds

Let `X` be a `C¹` vector field on a Hausdorff boundaryless manifold `M`, `W` an open subset of
`M`, and `X'` a `C¹` vector field on the open submanifold `W`. The tangent spaces of `W` are those
of `M`, so it makes sense to ask that `X' y = X y` for the points `y` of `W` lying in an open set
`U`. This file shows that the two flows then agree along every trajectory segment on which the
fields agree.

* If the trajectory of `x ∈ W` under `X` stays in `U ∩ W` for the times between `0` and `t`, then
  the trajectory of `x` under `X'` is defined up to time `t`, and it is the same curve
  (`TauCeti.coe_flowOf_opens_eq_flowOf`).
* If the trajectory of `y ∈ W` under `X'` stays over `U` for the times between `0` and `t`, then
  the trajectory of `y` under `X` is defined up to time `t`, and it is the same curve
  (`TauCeti.flowOf_coe_eq_coe_flowOf_opens`).

In both cases the segment lies in an open interval of times on which the trajectory stays in the
open set where the fields agree (`TauCeti.exists_Ioo_forall_mem_flowDomain_and_flowOf_mem`). On
that interval the trajectory, carried from `W` to `M` by the inclusion or lifted from `M` to `W`,
is an integral curve of the other field, and uniqueness of maximal integral curves concludes.
The second comparison follows the proof of Tau Ceti's
`TauCeti.timeDependentFlowOf_restrict_opens`
(`TauCeti/Geometry/Manifold/Flow/TimeDependent/Opens.lean`),
where the field on the open set is the restriction of a time-dependent field on `M`; here the two
fields need only agree over `U`. No completeness of the model space is needed.

## Main results

* `TauCeti.coe_flowOf_opens_eq_flowOf`: a trajectory of `X` in `U ∩ W` is a trajectory of `X'`.
* `TauCeti.flowOf_coe_eq_coe_flowOf_opens`: a trajectory of `X'` over `U` is a trajectory of `X`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 6, on maximal flows of vector
  fields and the uniqueness of their integral curves.
-/

public section

open Set Filter TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- **A trajectory segment in an open set lies in a longer one.** If the trajectory of `x` under
a `C¹` field `v` is defined up to time `t` and lies in an open set `O` for the times between `0`
and `t`, then it is defined and lies in `O` for all times of an open interval containing those
times. -/
theorem exists_Ioo_forall_mem_flowDomain_and_flowOf_mem {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {O : Set M} (hO : IsOpen O)
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v)
    (htO : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) O) :
    ∃ a b, uIcc 0 t ⊆ Ioo a b ∧ ∀ s ∈ Ioo a b, (s, x) ∈ flowDomain v ∧ flowOf v s x ∈ O := by
  have hdom : IsOpen {s | (s, x) ∈ flowDomain v} := by
    simpa only [mem_flowDomain, ofPred_mem_eq] using isOpen_maximalIntegralCurveInterval
  have hS : IsOpen ({s | (s, x) ∈ flowDomain v} ∩ (fun s ↦ flowOf v s x) ⁻¹' O) :=
    (isMIntegralCurveOn_flowOf hv x).continuousOn.isOpen_inter_preimage hdom hO
  obtain ⟨a, b, hsub, hab⟩ := hS.exists_Ioo_subset_of_uIcc_subset
    fun s hs ↦ ⟨uIcc_subset_setOf_mem_flowDomain ht hs, htO hs⟩
  exact ⟨a, b, hsub, fun s hs ↦ hab hs⟩

variable {W : Opens M} {X : (x : M) → TangentSpace I x} {X' : (y : W) → TangentSpace I y}
  (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
  (hX' : CMDiff 1 (fun y ↦ (⟨y, X' y⟩ : TangentBundle I W)))
  {U : Set M} (hU : IsOpen U) (hXX' : ∀ y : W, (y : M) ∈ U → X' y = X y) {t : ℝ}
include hX hX' hU hXX'

/-- **A trajectory in the open submanifold where the fields agree.** Let `X` be a `C¹` field on
`M`, `X'` a `C¹` field on an open submanifold `W`, and `U` an open set over which `X'` agrees
with `X`. If the trajectory of `x ∈ W` under `X` is defined up to time `t` and lies in `U ∩ W`
for the times between `0` and `t`, then the trajectory of `x` under `X'` is defined up to time
`t`, and the two trajectories have the same point at time `t`. -/
theorem coe_flowOf_opens_eq_flowOf {x : M} (hx : x ∈ W) (ht : (t, x) ∈ flowDomain X)
    (htU : MapsTo (fun s ↦ flowOf X s x) (uIcc 0 t) (U ∩ W)) :
    (t, (⟨x, hx⟩ : W)) ∈ flowDomain (M := W) X' ∧
      (flowOf (M := W) X' t ⟨x, hx⟩ : M) = flowOf X t x := by
  obtain ⟨a, b, hsub, hab⟩ :=
    exists_Ioo_forall_mem_flowDomain_and_flowOf_mem hX (hU.inter W.isOpen) ht htU
  have h0 : (0 : ℝ) ∈ Ioo a b := hsub left_mem_uIcc
  have htab : t ∈ Ioo a b := hsub right_mem_uIcc
  -- The trajectory of `x` under `X`, lifted to `W` where it lies in `W`.
  classical
  set γ : ℝ → W := fun s ↦ if h : flowOf X s x ∈ W then ⟨_, h⟩ else ⟨x, hx⟩ with hγ_def
  have hγ (s : ℝ) (hs : s ∈ Ioo a b) : (γ s : M) = flowOf X s x := by
    have hm : flowOf X s x ∈ W := (hab s hs).2.2
    simp only [hγ_def, hm, ↓reduceDIte]
  have hcurve : IsMIntegralCurveOn γ X' (Ioo a b) := fun s hs ↦ by
    have h₁ : HasMFDerivAt 𝓘(ℝ) I (Subtype.val ∘ γ) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (flowOf X s x))) :=
      (isMIntegralCurveAt_flowOf hX (hab s hs).1).hasMFDerivAt.congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hγ r hr)
    have hd : MDifferentiableAt 𝓘(ℝ) I γ s :=
      Manifold.mdifferentiableAt_subtype_val_comp_iff.1 h₁.mdifferentiableAt
    refine (hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)).hasMFDerivWithinAt
    have hXs : X' (γ s) = X (flowOf X s x) := by
      rw [hXX' _ (by rw [hγ s hs]; exact (hab s hs).2.1), hγ s hs]
    rw [← Manifold.mfderiv_subtype_val_comp_apply, h₁.mfderiv, hXs]
    -- The two sides differ only in the tangent space at `γ s` or at its image in `M`, both `E`.
    rfl
  have hγ0 : γ 0 = ⟨x, hx⟩ := Subtype.ext ((hγ 0 h0).trans (flowOf_zero X x))
  have hdom := hcurve.sub_mem_flowDomain h0 htab
  have heq := hcurve.flowOf_sub_eq hX' h0 htab
  rw [sub_zero, hγ0] at hdom heq
  refine ⟨hdom, ?_⟩
  rw [heq]
  exact hγ t htab

/-- **A trajectory of a field on an open submanifold, read in the manifold.** Let `X` be a `C¹`
field on `M`, `X'` a `C¹` field on an open submanifold `W`, and `U` an open set over which `X'`
agrees with `X`. If the trajectory of `y ∈ W` under `X'` is defined up to time `t` and lies over
`U` for the times between `0` and `t`, then the trajectory of `y` under `X` is defined up to time
`t`, and the two trajectories have the same point at time `t`. -/
theorem flowOf_coe_eq_coe_flowOf_opens {y : W} (ht : (t, y) ∈ flowDomain (M := W) X')
    (htU : MapsTo (fun s ↦ (flowOf (M := W) X' s y : M)) (uIcc 0 t) U) :
    (t, (y : M)) ∈ flowDomain X ∧ flowOf X t y = (flowOf (M := W) X' t y : M) := by
  obtain ⟨a, b, hsub, hab⟩ := exists_Ioo_forall_mem_flowDomain_and_flowOf_mem hX'
    (hU.preimage continuous_subtypeVal) ht htU
  have h0 : (0 : ℝ) ∈ Ioo a b := hsub left_mem_uIcc
  have htab : t ∈ Ioo a b := hsub right_mem_uIcc
  -- The trajectory of `y` under `X'`, carried to `M` by the inclusion.
  have hcurve : IsMIntegralCurveOn (Subtype.val ∘ fun s ↦ flowOf (M := W) X' s y) X (Ioo a b) :=
    ((isMIntegralCurveOn_flowOf hX' y).mono fun s hs ↦ (hab s hs).1).map_of_mfderiv_eq
      (fun _ _ ↦ contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
      fun s hs ↦ by rw [Manifold.mfderiv_subtype_val_apply]; exact hXX' _ (hab s hs).2
  have hdom := hcurve.sub_mem_flowDomain h0 htab
  have heq := hcurve.flowOf_sub_eq hX h0 htab
  simp only [sub_zero, Function.comp_apply, flowOf_zero] at hdom heq
  exact ⟨hdom, heq⟩

end TauCeti

end
